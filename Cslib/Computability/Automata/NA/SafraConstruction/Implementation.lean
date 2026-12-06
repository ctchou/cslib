/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.SafraConstruction.SafraSpec

/-! # Implementation of the Safra construction

-/

@[expose] public section

namespace Cslib.SafraConstruction

open Descriptive List Set Automata

variable {State Symbol : Type*}

namespace MacroState

noncomputable abbrev kidHost (ms : MacroState State) (s : ms.states) : List ℕ :=
  let host := ms.host s
  host ++ [(Tree.kidsAt ms.safraTree host).ncard]

def nextHosts (ms : MacroState State) (na : NA.Buchi State Symbol) (a : Symbol)
    (s' : State) : Set (List ℕ) :=
  { x : List ℕ | ∃ s, na.Tr s a s' ∧
    ∃ h : s ∈ ms.states,
      (s' ∉ na.accept ∧ x = ms.host ⟨s, h⟩) ∨
      (s' ∈ na.accept ∧ x = ms.kidHost ⟨s, h⟩) }

theorem nextHosts_nonempty (ms : MacroState State) (na : NA.Buchi State Symbol) (a : Symbol)
    (s' : State) (h : s' ∈ na.setImage ms.states a) : (ms.nextHosts na a s').Nonempty := by
  obtain ⟨s, hs, htr⟩ := LTS.mem_setImage.mp h
  by_cases hacc : s' ∈ na.accept
  · exact ⟨ms.kidHost ⟨s, hs⟩, s, htr, hs, .inr ⟨hacc, rfl⟩⟩
  · exact ⟨ms.host ⟨s, hs⟩, s, htr, hs, .inl ⟨hacc, rfl⟩⟩

theorem nextHosts_finite [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) (s' : State) : (ms.nextHosts na a s').Finite := by
  refine ((finite_range ms.host).union
    (finite_range fun s : ms.states => ms.kidHost s)).subset ?_
  rintro x ⟨s, -, hs, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩
  · exact .inl ⟨⟨s, hs⟩, rfl⟩
  · exact .inr ⟨⟨s, hs⟩, rfl⟩

noncomputable def minNextHost [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) (s' : na.setImage ms.states a) : List ℕ :=
  let hfin := ms.nextHosts_finite na a s'.val
  let hne := ms.nextHosts_nonempty na a s'.val s'.property
  deepLeftMin _ hfin hne

noncomputable def next [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) : MacroState State where
  states := na.setImage ms.states a
  host := ms.minNextHost na a
  accept := ms.accept
  stableTree := ms.stableTree

open Classical in
noncomputable def trimHost (ms : MacroState State) (x : List ℕ) : List ℕ :=
  match x.inits.find? fun y ↦ ¬ y ∈ range ms.host with
  | some y => y
  | none => x

def trimmedHosts (ms : MacroState State) : Set (List ℕ) :=
  { y | ∃ x ∈ range ms.host, ms.trimHost x = y ∧ x ≠ y }

noncomputable def trim (ms : MacroState State) : MacroState State where
  states := ms.states
  host := ms.trimHost ∘ ms.host
  accept := ms.trimmedHosts
  stableTree := ms.stableTree

/-- `trimHost x` is either `x` itself, when all prefixes of `x` are hosts, or the shortest prefix
of `x` that is not a host. -/
theorem trimHost_spec (ms : MacroState State) (x : List ℕ) :
    (ms.trimHost x = x ∧ ∀ z, z <+: x → z ∈ range ms.host) ∨
    (ms.trimHost x <+: x ∧ ms.trimHost x ∉ range ms.host ∧
      ∀ z, z <+: ms.trimHost x → z ≠ ms.trimHost x → z ∈ range ms.host) := by
  unfold trimHost
  split
  next y h =>
    refine .inr ⟨(mem_inits _ _).mp (mem_of_find?_eq_some h), by simpa using find?_some h,
      fun z hz hne ↦ ?_⟩
    obtain ⟨-, i, hi, hxi, hmin⟩ := find?_eq_some_iff_getElem.mp h
    rw [getElem_inits] at hxi
    subst hxi
    have hzi : z.length < i := by grind [hz.length_le, hz.eq_of_length]
    have hz' : x.inits[z.length] = z := by
      grind [getElem_inits, prefix_iff_eq_take, hz.trans (take_prefix i x)]
    simpa [hz'] using hmin z.length hzi
  next h => exact .inl ⟨rfl, fun z hz ↦ by simpa using find?_inits_eq_none h hz⟩

theorem trimHost_eq_self (ms : MacroState State) {x : List ℕ}
    (h : ∀ z, z <+: x → z ∈ range ms.host) : ms.trimHost x = x := by
  rcases ms.trimHost_spec x with ⟨h1, -⟩ | ⟨h1, h2, -⟩
  · exact h1
  · exact absurd (h _ h1) h2

theorem trimHost_prefix (ms : MacroState State) (x : List ℕ) : ms.trimHost x <+: x := by
  rcases ms.trimHost_spec x with ⟨h1, -⟩ | ⟨h1, -, -⟩
  · exact (congrArg (· <+: x) h1).mpr (prefix_refl x)
  · exact h1

/-- The hosts after trimming are closed under prefixes. -/
theorem trim_host_prefix (ms : MacroState State) (t : ms.trim.states) {z : List ℕ}
    (hz : z <+: ms.trim.host t) : z ∈ range ms.trim.host := by
  change z <+: ms.trimHost (ms.host t) at hz
  by_cases hzy : z = ms.trimHost (ms.host t)
  · exact ⟨t, hzy.symm⟩
  -- every prefix of `z` is an untrimmed host
  have hall : ∀ w, w <+: z → w ∈ range ms.host := by
    intro w hw
    rcases ms.trimHost_spec (ms.host t) with ⟨h1, h2⟩ | ⟨-, -, h3⟩
    · exact h2 w (hw.trans (h1 ▸ hz))
    · refine h3 w (hw.trans hz) fun hwy => hzy ?_
      exact (hz.eq_of_length (le_antisymm hz.length_le (hwy ▸ hw.length_le)))
  obtain ⟨u, hu⟩ := hall z (prefix_refl z)
  exact ⟨u, show ms.trimHost (ms.host u) = z by rw [hu]; exact ms.trimHost_eq_self (hu ▸ hall)⟩

/-- No host after trimming strictly extends a trimmed host. -/
theorem trimmedHosts_not_lt (ms : MacroState State) {y : List ℕ} (hy : y ∈ ms.trimmedHosts)
    (t : ms.trim.states) (hyt : y <+: ms.trim.host t) : ms.trim.host t = y := by
  obtain ⟨x, -, rfl, hne⟩ := hy
  change ms.trimHost x <+: ms.trimHost (ms.host t) at hyt
  rcases ms.trimHost_spec x with ⟨h1, -⟩ | ⟨-, hnot, -⟩
  · exact absurd h1.symm hne
  by_contra hne'
  rcases ms.trimHost_spec (ms.host t) with ⟨h1, h2⟩ | ⟨-, -, h3⟩
  · exact hnot (h2 _ (h1 ▸ hyt))
  · exact hnot (h3 _ hyt (Ne.symm hne'))

theorem trim_accept_leaves (ms : MacroState State) :
    ms.trim.accept ⊆ Tree.leaves ms.trim.safraTree := by
  intro y hy
  refine ⟨?_, Set.eq_empty_iff_forall_notMem.2 fun k hk => ?_⟩
  · obtain ⟨_, ⟨t, rfl⟩, rfl, -⟩ := hy
    exact ms.trim.host_mem_safraTree t
  · obtain ⟨_, ⟨t, rfl⟩, hyk⟩ := hk
    have hyt : y <+: ms.trim.host t := (prefix_append y [k]).trans hyk
    have := hyk.length_le
    rw [ms.trimmedHosts_not_lt hy t hyt] at this
    simp at this

noncomputable def pack (ms : MacroState State) : MacroState State where
  states := ms.states
  host := Tree.packPath ms.safraTree ∘ ms.host
  accept := Tree.packPath ms.safraTree '' ms.accept
  stableTree := Tree.maxOrdered ms.safraTree

/-- The nodes of the Safra tree after packing are the packed nodes of the Safra tree. -/
theorem pack_mem_safraTree (ms : MacroState State) {x : List ℕ} :
    x ∈ ms.pack.safraTree ↔ ∃ z ∈ ms.safraTree, Tree.packPath ms.safraTree z = x := by
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, hx⟩
    obtain ⟨z, hz, rfl⟩ := Tree.exists_packPath_eq_of_prefix _ hx
    exact ⟨z, ⟨_, ⟨t, rfl⟩, hz⟩, rfl⟩
  · rintro ⟨z, ⟨_, ⟨t, rfl⟩, hz⟩, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, Tree.packPath_prefix _ hz⟩

theorem pack_safraTree (ms : MacroState State) :
    ms.pack.safraTree = Tree.pack (ms.safraTree) := by
  ext x
  exact ms.pack_mem_safraTree

/-- Trimming followed by packing always yields a well-formed macro state. -/
theorem trim_pack_wellFormed (ms : MacroState State) : ms.trim.pack.WellFormed where
  safraTree_orderd :=
    ms.trim.pack_safraTree ▸ Tree.pack_ordered _
  host_surjOn_safraTree := by
    intro x hx
    obtain ⟨z, ⟨_, ⟨t, rfl⟩, hz⟩, rfl⟩ := ms.trim.pack_mem_safraTree.1 hx
    obtain ⟨u, hu⟩ := ms.trim_host_prefix t hz
    exact ⟨u, trivial, by rw [← hu]; rfl⟩
  accept_leaves := by
    rintro _ ⟨y, hy, rfl⟩
    rw [ms.trim.pack_safraTree]
    exact Tree.packPath_leaves _ (ms.trim_accept_leaves hy)
  stableTree_le_safraTree :=
    ms.trim.pack_safraTree ▸ Tree.maxOrdered_le_pack _

noncomputable def step [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) : MacroState State :=
  (ms.next na a).trim.pack

theorem step_forward [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) {s s' : State} (h : s ∈ ms.states) (h' : s' ∈ (ms.step na a).states)
    (htr : na.Tr s a s') :
    ((DeepLeft ((ms.step na a).host ⟨s', h'⟩) (ms.host ⟨s, h⟩) ∧
        (s' ∈ na.accept → (ms.step na a).host ⟨s', h'⟩ ≠ ms.host ⟨s, h⟩)) ∨
      ((ms.step na a).host ⟨s', h'⟩ <+: ms.host ⟨s, h⟩ ∧
        (ms.step na a).host ⟨s', h'⟩ ∈ (ms.step na a).accept)) ∧
    (∀ y, y <+: ms.host ⟨s, h⟩ → y <+: (ms.step na a).host ⟨s', h'⟩ →
      y ∈ (ms.step na a).stableTree) := by
  let n := ms.next na a
  let T := n.trim.safraTree
  let m := n.host ⟨s', h'⟩
  let t := n.trimHost m
  let x := ms.host ⟨s, h⟩
  change ((DeepLeft (Tree.packPath T t) x ∧ (s' ∈ na.accept → Tree.packPath T t ≠ x)) ∨
      (Tree.packPath T t <+: x ∧ Tree.packPath T t ∈ Tree.packPath T '' n.trimmedHosts)) ∧
    (∀ y, y <+: x → y <+: Tree.packPath T t → y ∈ Tree.maxOrdered T)
  -- `m` is the `DeepLeft` minimum of the candidate hosts of `s'`
  have hmin := fun y hy ↦ le_deepLeftMin _ (ms.nextHosts_finite na a s') (y := y) hy
  have hmk : s' ∈ na.accept → DeepLeft m (ms.kidHost ⟨s, h⟩) :=
    fun hacc => hmin _ ⟨s, htr, h, .inr ⟨hacc, rfl⟩⟩
  have hm : DeepLeft m x := by
    by_cases hacc : s' ∈ na.accept
    · exact deepLeft_trans (hmk hacc) (Or.inl (prefix_append _ _))
    · exact hmin _ ⟨s, htr, h, .inl ⟨hacc, rfl⟩⟩
  have hT : t ∈ T := n.trim.host_mem_safraTree ⟨s', h'⟩
  have htm : t <+: m := n.trimHost_prefix m
  refine ⟨?_, ?_⟩
  · rcases n.trimHost_spec m with ⟨ht, -⟩ | ⟨-, hnot, -⟩
    · -- `m` is not trimmed
      have ht : t = m := ht
      rw [ht]
      refine Or.inl ⟨deepLeft_trans (Tree.packPath_deepLeft T m) hm, fun hacc heq => ?_⟩
      have hd : DeepLeft x m := heq ▸ Tree.packPath_deepLeft T m
      rcases deepLeft_trans hd (hmk hacc) with hp | ⟨-, hnp⟩
      · have := hp.length_le
        simp only [length_append, length_singleton] at this
        exact absurd this (by lia)
      · exact hnp (prefix_append _ _)
    · -- `m` is trimmed to `t`, which becomes an accepting node
      have hacc' : Tree.packPath T t ∈ Tree.packPath T '' n.trimmedHosts :=
        ⟨t, ⟨m, ⟨⟨s', h'⟩, rfl⟩, rfl, fun he => hnot ⟨⟨s', h'⟩, he⟩⟩, rfl⟩
      by_cases hpre : Tree.packPath T t <+: x
      · exact Or.inr ⟨hpre, hacc'⟩
      refine Or.inl ⟨?_, fun _ heq => hpre (heq ▸ prefix_refl _)⟩
      rcases prefix_deepLeft htm hm with htx | htx
      · rcases Tree.packPath_deepLeft T t with hp | ⟨hlt, hnp⟩
        · have := hp.eq_of_length (by simp [Tree.packPath_length])
          exact absurd (this ▸ htx) hpre
        · exact Or.inr ⟨lt_not_prefix_right_is_prefix_lt hlt htx,
            lt_not_prefix_right_is_prefix_not_prefix hlt hnp htx⟩
      · exact deepLeft_trans (Tree.packPath_deepLeft T t) htx
  · intro y hyx hyt
    obtain ⟨z, hzt, rfl⟩ := Tree.exists_packPath_eq_of_prefix T hyt
    have hzy : z = Tree.packPath T z :=
      deepLeft_antisymm
        (prefix_deepLeft_has_prefix (hzt.trans htm) hm hyx (Tree.packPath_length T z).symm)
        (Tree.packPath_deepLeft T z)
    rw [← hzy]
    exact Tree.mem_maxOrdered_of_packPath_eq (Tree.mem_of_prefix hzt hT) hzy.symm

/-- Every node of the trimmed next Safra tree is either an old node or a new kid. -/
theorem mem_next_trim_safraTree [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {p : List ℕ}
    (hp : p ∈ (ms.next na a).trim.safraTree) :
    p ∈ ms.safraTree ∨ ∃ u : ms.states, p = ms.kidHost u := by
  obtain ⟨_, ⟨w, rfl⟩, hpw⟩ := hp
  have hpw : p <+: (ms.next na a).host w := hpw.trans ((ms.next na a).trimHost_prefix _)
  obtain ⟨u, -, hu, hc⟩ := deepLeftMin_mem _ (ms.nextHosts_finite na a w.val)
    (ms.nextHosts_nonempty na a w.val w.property)
  rcases hc with ⟨-, hm⟩ | ⟨-, hm⟩
  · have hm : (ms.next na a).host w = ms.host ⟨u, hu⟩ := hm
    exact Or.inl ⟨_, ⟨⟨u, hu⟩, rfl⟩, hm ▸ hpw⟩
  · have hm : (ms.next na a).host w = ms.host ⟨u, hu⟩ ++
        [(Tree.kidsAt ms.safraTree (ms.host ⟨u, hu⟩)).ncard] := hm
    rcases prefix_concat_iff.mp (hm ▸ hpw) with he | hp
    · exact Or.inr ⟨⟨u, hu⟩, he⟩
    · exact Or.inl ⟨_, ⟨⟨u, hu⟩, rfl⟩, hp⟩

/-- A new kid that is already an old node cannot be in the stable tree of the next step. -/
theorem kidHost_not_mem [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) (u : ms.states) (h1 : ms.kidHost u ∈ ms.safraTree)
    (h2 : ms.kidHost u ∈ Tree.maxOrdered (ms.next na a).trim.safraTree) : False := by
  let p := ms.host u
  let K := Tree.kidsAt ms.safraTree p
  change p ++ [K.ncard] ∈ ms.safraTree at h1
  change p ++ [K.ncard] ∈ Tree.maxOrdered _ at h2
  have hfin : K.Finite := by
    refine (finite_range fun v : ms.states => (ms.host v).getD p.length 0).subset ?_
    intro j hj
    obtain ⟨_, ⟨v, rfl⟩, r, hr⟩ := hj
    exact ⟨v, by simp [← hr]⟩
  have hsub : (↑(Finset.range (K.ncard + 1)) : Set ℕ) ⊆ K := by
    intro j hj
    simp only [Finset.coe_range, Set.mem_Iio] at hj
    rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj | rfl
    · have hjT : p ++ [j] ∈ Tree.maxOrdered (ms.next na a).trim.safraTree :=
        Tree.maxOrdered_ordered _ ⟨p, Tree.mem_of_append h2⟩ hj.le h2
      rcases ms.mem_next_trim_safraTree na a (Tree.maxOrdered_le _ hjT) with h | ⟨v, hv⟩
      · exact h
      · obtain ⟨hpv, hjv⟩ := append_inj' hv rfl
        have hjv := singleton_inj.mp hjv
        exfalso
        rw [hjv, ← hpv] at hj
        exact lt_irrefl _ hj
    · exact h1
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_range] at this
  lia

theorem step_backward [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) {s' : State} (h' : s' ∈ (ms.step na a).states) {x : List ℕ}
    (hx : x ∈ ms.safraTree) (hxs : x ∈ (ms.step na a).stableTree)
    (hxh : x <+: (ms.step na a).host ⟨s', h'⟩) :
    ∃ s, ∃ h : s ∈ ms.states, na.Tr s a s' ∧ x <+: ms.host ⟨s, h⟩ ∧
      ((x ≠ (ms.step na a).host ⟨s', h'⟩ ∨ x ∈ (ms.step na a).accept) →
        (x ≠ ms.host ⟨s, h⟩ ∨ s' ∈ na.accept)) := by
  let n := ms.next na a
  let T := n.trim.safraTree
  let m := n.host ⟨s', h'⟩
  let t := n.trimHost m
  change x ∈ Tree.maxOrdered T at hxs
  change x <+: Tree.packPath T t at hxh
  change ∃ s, ∃ h : s ∈ ms.states, na.Tr s a s' ∧ x <+: ms.host ⟨s, h⟩ ∧
      ((x ≠ Tree.packPath T t ∨ x ∈ Tree.packPath T '' n.trimmedHosts) →
        (x ≠ ms.host ⟨s, h⟩ ∨ s' ∈ na.accept))
  have hxT : x ∈ T := Tree.maxOrdered_le T hxs
  have hxfix : Tree.packPath T x = x :=
    Tree.packPath_eq_self_of_ordered (Tree.maxOrdered_le T) (Tree.maxOrdered_ordered T) hxs
  have hT : t ∈ T := n.trim.host_mem_safraTree ⟨s', h'⟩
  have htm : t <+: m := n.trimHost_prefix m
  -- `x` is a prefix of `t`, since `packPath T` fixes `x` and is injective on `T`
  have hxt : x <+: t := by
    obtain ⟨z, hzt, hz⟩ := Tree.exists_packPath_eq_of_prefix T hxh
    have := Tree.packPath_injOn T (Tree.mem_of_prefix hzt hT) hxT (hz.trans hxfix.symm)
    exact this ▸ hzt
  -- `m` comes from some predecessor `s` of `s'`
  obtain ⟨s, htr, hs, hc⟩ := deepLeftMin_mem _ (ms.nextHosts_finite na a s')
    (ms.nextHosts_nonempty na a s' h')
  refine ⟨s, hs, htr, ?_⟩
  rcases hc with ⟨-, hm⟩ | ⟨hacc, hm⟩
  · have hm : m = ms.host ⟨s, hs⟩ := hm
    refine ⟨hm ▸ hxt.trans htm, fun hcond => Or.inl fun heq => ?_⟩
    have hxm : x = m := heq.trans hm.symm
    have htx : x = t := hxt.eq_of_length (le_antisymm hxt.length_le (hxm ▸ htm.length_le))
    rcases hcond with hne | ⟨y, hy, hyx⟩
    · exact hne (by rw [← htx, hxfix])
    · obtain ⟨_, ⟨u, rfl⟩, rfl, hne⟩ := hy
      have hyT : n.trimHost (n.host u) ∈ T := n.trim.host_mem_safraTree u
      have hyx' := Tree.packPath_injOn T hyT hxT (hyx.trans hxfix.symm)
      rcases n.trimHost_spec (n.host u) with ⟨h1, -⟩ | ⟨-, hnot, -⟩
      · exact hne h1.symm
      · exact hnot ⟨⟨s', h'⟩, by rw [hyx', hxm]⟩
  · have hm : m = ms.kidHost ⟨s, hs⟩ := hm
    refine ⟨?_, fun _ => Or.inr hacc⟩
    rcases prefix_concat_iff.mp (hm ▸ hxt.trans htm) with hxe | hxp
    · have hxk : x = ms.kidHost ⟨s, hs⟩ := hxe
      rw [hxk] at hx hxs
      exact (ms.kidHost_not_mem na a ⟨s, hs⟩ hx hxs).elim
    · exact hxp

end MacroState

def macroStart (na : NA.Buchi State Symbol) : MacroState State where
  states := na.start
  host _ := []
  stableTree := ⊥
  accept := ∅

theorem macroStart_wellFormed (na : NA.Buchi State Symbol) : (macroStart na).WellFormed where
  safraTree_orderd := by
    rintro x a b - ⟨_, ⟨s, rfl⟩, hx⟩
    exact absurd (prefix_nil.mp hx) (by simp)
  host_surjOn_safraTree := by
    rintro x ⟨_, ⟨s, rfl⟩, hx⟩
    exact ⟨s, trivial, (prefix_nil.mp hx).symm⟩
  accept_leaves := empty_subset _
  stableTree_le_safraTree := bot_le

noncomputable def macroDA [Finite State] (na : NA.Buchi State Symbol) :
    DA.Rabin (MacroState State) Symbol where
  tr ms a := ms.step na a
  start := macroStart na
  pairs := range fun x : List ℕ => ({ms | x ∈ ms.accept}, {ms | x ∉ ms.stableTree})

theorem safraSpec_macroDA [Finite State] (na : NA.Buchi State Symbol) :
    SafraSpec na (macroDA na) where
  start_states := rfl
  start_wf := macroStart_wellFormed na
  tr_states _ _ := rfl
  tr_wf ms a := (ms.next na a).trim_pack_wellFormed
  tr_forward ms a _ _ h h' htr := ms.step_forward na a h h' htr
  tr_backward ms a _ h' _ hx hxs hxh := ms.step_backward na a h' hx hxs hxh
  pairs := rfl

end Cslib.SafraConstruction
