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

/-- `ms.newHost s` returns the path to a new kid of `ms.host s` that is to the right of
all its existing kids. -/
noncomputable abbrev newHost (ms : MacroState State) (s : ms.states) : List ℕ :=
  let host := ms.host s
  host ++ [(Tree.kidsAt ms.safraTree host).ncard]

/-- `ms.nextHosts na a s'` is the set of all candidate Safra tree paths that a state `s'`
that is a possible `na` next-state of a state `s ∈ ms.states` may have.  Basically `s'`
inherits the host path of `s` if `s'` is not an accepting state, but otherwise becomes
a new kid of that host. -/
def nextHosts (ms : MacroState State) (na : NA.Buchi State Symbol) (a : Symbol)
    (s' : State) : Set (List ℕ) :=
  { x : List ℕ | ∃ s, na.Tr s a s' ∧
    ∃ h : s ∈ ms.states,
      (s' ∉ na.accept ∧ x = ms.host ⟨s, h⟩) ∨
      (s' ∈ na.accept ∧ x = ms.newHost ⟨s, h⟩) }

/-- `ms.nextHosts na a s'` is nonempty if `s'` is a possible `na` next-state of
a state `s ∈ ms.states`. -/
theorem nextHosts_nonempty (ms : MacroState State) (na : NA.Buchi State Symbol) (a : Symbol)
    (s' : State) (h : s' ∈ na.setImage ms.states a) : (ms.nextHosts na a s').Nonempty := by
  obtain ⟨s, hs, htr⟩ := LTS.mem_setImage.mp h
  by_cases hacc : s' ∈ na.accept
  · exact ⟨ms.newHost ⟨s, hs⟩, s, htr, hs, .inr ⟨hacc, rfl⟩⟩
  · exact ⟨ms.host ⟨s, hs⟩, s, htr, hs, .inl ⟨hacc, rfl⟩⟩

/-- `ms.nextHosts na a s'` is finite if `na` has only finitely many states. -/
theorem nextHosts_finite [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) (s' : State) : (ms.nextHosts na a s').Finite := by
  refine ((finite_range ms.host).union
    (finite_range fun s : ms.states => ms.newHost s)).subset ?_
  rintro x ⟨s, -, hs, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩
  · exact .inl ⟨⟨s, hs⟩, rfl⟩
  · exact .inr ⟨⟨s, hs⟩, rfl⟩

/-- `minNextHost` selects the minimum path from `nextHosts` according to the `DeepLeft` order. -/
noncomputable def minNextHost [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) (s' : na.setImage ms.states a) : List ℕ :=
  let hfin := ms.nextHosts_finite na a s'.val
  let hne := ms.nextHosts_nonempty na a s'.val s'.property
  deepLeftMin _ hfin hne

/-- `ms.next na a` is the first sub-step of the macro-automaton in the Safra construction.
It computes the next-states as in the subset construction and keeps only a single
`minNextHost` for each next-state. -/
noncomputable def next [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) : MacroState State where
  states := na.setImage ms.states a
  host := ms.minNextHost na a
  accept := ms.accept
  stableTree := ms.stableTree

open Classical in
/-- `ms.trimHost x` returns the shortest prefix of `x` that is not the host of any state
in `ms.states` if such a prefix exists, or `x` itself otherwise. -/
noncomputable def trimHost (ms : MacroState State) (x : List ℕ) : List ℕ :=
  match x.inits.find? fun y ↦ ¬ y ∈ range ms.host with
  | some y => y
  | none => x

/-- `ms.trimmedHosts` is the set of hosts of `ms.states` that are made shorter by `ms.trimHost`. -/
def trimmedHosts (ms : MacroState State) : Set (List ℕ) :=
  { y | ∃ x ∈ range ms.host, ms.trimHost x = y ∧ x ≠ y }

/-- `ms.trim na a` is the second sub-step of the macro-automaton in the Safra construction. Its
ultimate effect is to re-establish `WellFormed.{host_surjOn_safraTree,accept_leaves}`. -/
noncomputable def trim (ms : MacroState State) : MacroState State where
  states := ms.states
  host := ms.trimHost ∘ ms.host
  accept := ms.trimmedHosts
  stableTree := ms.stableTree

/-- `ms.trimHost x` is either `x` itself, when all prefixes of `x` are hosts, or
the shortest prefix of `x` that is not a host. -/
theorem trimHost_spec (ms : MacroState State) (x : List ℕ) :
    (ms.trimHost x = x ∧ ∀ z, z <+: x → z ∈ range ms.host) ∨
    (ms.trimHost x <+: x ∧ ms.trimHost x ∉ range ms.host ∧
      ∀ z, z <+: ms.trimHost x → z ≠ ms.trimHost x → z ∈ range ms.host) := by
  unfold trimHost
  split
  next y h =>
    exact .inr ⟨find?_isPrefix h, by simpa using find?_some h,
      fun z hz hne ↦ by simpa using false_of_isPrefix_find? h hz hne⟩
  next h => exact .inl ⟨rfl, fun z hz ↦ by simpa using find?_inits_eq_none h hz⟩

/-- If all prefixes of `x` is a host, then `x` is not trimmed. -/
theorem trimHost_eq_self (ms : MacroState State) {x : List ℕ}
    (h : ∀ z, z <+: x → z ∈ range ms.host) : ms.trimHost x = x := by
  rcases ms.trimHost_spec x with ⟨h1, -⟩ | ⟨h1, h2, -⟩
  · exact h1
  · exact absurd (h _ h1) h2

/-- ms.trimHost x` is always a prefix of `x`. -/
theorem trimHost_prefix (ms : MacroState State) (x : List ℕ) : ms.trimHost x <+: x := by
  rcases ms.trimHost_spec x with ⟨h1, -⟩ | ⟨h1, -, -⟩
  · exact (congrArg (· <+: x) h1).mpr (prefix_refl x)
  · exact h1

/-- A host that is trimmed to a non-host yields a trimmed host. -/
theorem trimHost_mem_trimmedHosts (ms : MacroState State) (s : ms.states)
    (h : ms.trimHost (ms.host s) ∉ range ms.host) : ms.trimHost (ms.host s) ∈ ms.trimmedHosts :=
  ⟨_, ⟨s, rfl⟩, rfl, fun he ↦ h ⟨s, he⟩⟩

/-- The hosts after trimming are closed under prefixes. -/
theorem trim_host_prefix_mem_range (ms : MacroState State) (s : ms.trim.states) {z : List ℕ}
    (hz : z <+: ms.trim.host s) : z ∈ range ms.trim.host := by
  simp only [trim, Function.comp_def] at hz
  by_cases hzy : z = ms.trimHost (ms.host s)
  · exact ⟨s, hzy.symm⟩
  -- every prefix of `z` is an untrimmed host
  have hall : ∀ w, w <+: z → w ∈ range ms.host := by
    intro w hw
    rcases ms.trimHost_spec (ms.host s) with ⟨h1, h2⟩ | ⟨-, -, h3⟩
    · exact h2 w (hw.trans (h1 ▸ hz))
    · refine h3 w (hw.trans hz) fun hwy ↦ hzy ?_
      exact (hz.eq_of_length (le_antisymm hz.length_le (hwy ▸ hw.length_le)))
  obtain ⟨u, hu⟩ := hall z (prefix_refl z)
  exact ⟨u, (congrArg ms.trimHost hu).trans (ms.trimHost_eq_self hall)⟩

/-- No host after trimming strictly extends a trimmed host. -/
theorem trimmedHosts_not_lt_host (ms : MacroState State) {x : List ℕ} (hx : x ∈ ms.trimmedHosts)
    (s : ms.trim.states) (hxs : x <+: ms.trim.host s) : ms.trim.host s = x := by
  obtain ⟨z, -, rfl, hne⟩ := hx
  simp only [trim, Function.comp_def] at hxs ⊢
  rcases ms.trimHost_spec z with ⟨h1, -⟩ | ⟨-, hnot, -⟩
  · exact absurd h1.symm hne
  by_contra hne'
  rcases ms.trimHost_spec (ms.host s) with ⟨h1, h2⟩ | ⟨-, -, h3⟩
  · exact hnot (h2 _ (h1 ▸ hxs))
  · exact hnot (h3 _ hxs (Ne.symm hne'))

/-- Accepting paths are leaves in the Safra tree. -/
theorem trim_accept_leaves_safraTree (ms : MacroState State) :
    ms.trim.accept ⊆ Tree.leaves ms.trim.safraTree := by
  intro y hy
  refine ⟨?_, Set.eq_empty_iff_forall_notMem.2 fun k hk => ?_⟩
  · obtain ⟨_, ⟨t, rfl⟩, rfl, -⟩ := hy
    exact ms.trim.host_mem_safraTree t
  · obtain ⟨_, ⟨t, rfl⟩, hyk⟩ := hk
    have hyt : y <+: ms.trim.host t := (prefix_append y [k]).trans hyk
    have := hyk.length_le
    rw [ms.trimmedHosts_not_lt_host hy t hyt] at this
    simp at this

noncomputable def pack (ms : MacroState State) : MacroState State where
  states := ms.states
  host := Tree.packPath ms.safraTree ∘ ms.host
  accept := Tree.packPath ms.safraTree '' ms.accept
  stableTree := Tree.maxLower ms.safraTree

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
  safraTree_isLower :=
    ms.trim.pack_safraTree ▸ Tree.pack_isLower _
  host_surjOn_safraTree := by
    intro x hx
    obtain ⟨z, ⟨_, ⟨t, rfl⟩, hz⟩, rfl⟩ := ms.trim.pack_mem_safraTree.1 hx
    obtain ⟨u, hu⟩ := ms.trim_host_prefix_mem_range t hz
    exact ⟨u, trivial, by rw [← hu]; rfl⟩
  accept_leaves := by
    rintro _ ⟨y, hy, rfl⟩
    rw [ms.trim.pack_safraTree]
    exact Tree.packPath_leaves _ (ms.trim_accept_leaves_safraTree hy)
  stableTree_le_safraTree :=
    ms.trim.pack_safraTree ▸ Tree.maxLower_le_pack _

noncomputable def step [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) : MacroState State :=
  (ms.next na a).trim.pack

theorem step_host [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) {s' : State} (h' : s' ∈ (ms.step na a).states) :
    (ms.step na a).host ⟨s', h'⟩ =
      Tree.packPath (ms.next na a).trim.safraTree
        ((ms.next na a).trimHost ((ms.next na a).host ⟨s', h'⟩)) :=
  rfl

theorem step_accept [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) :
    (ms.step na a).accept =
      Tree.packPath (ms.next na a).trim.safraTree '' (ms.next na a).trimmedHosts :=
  rfl

theorem step_stableTree [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) : (ms.step na a).stableTree = Tree.maxLower (ms.next na a).trim.safraTree :=
  rfl

/-- Every node of the trimmed next Safra tree is either an old node or a new kid. -/
theorem mem_next_trim_safraTree [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {p : List ℕ}
    (hp : p ∈ (ms.next na a).trim.safraTree) :
    p ∈ ms.safraTree ∨ ∃ u : ms.states, p = ms.newHost u := by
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

/-- A finite set of naturals cannot contain all numbers up to its cardinality. -/
theorem _root_.Set.not_forall_le_ncard_mem {K : Set ℕ} (hK : K.Finite) :
    ¬ ∀ j ≤ K.ncard, j ∈ K := by
  intro h
  have := Set.ncard_le_ncard (s := ↑(Finset.range (K.ncard + 1)))
    (fun j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hK
  rw [Set.ncard_coe_finset, Finset.card_range] at this
  lia

/-- A new kid that is already an old node cannot be in the stable tree of the next step. -/
theorem newHost_not_mem [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) (u : ms.states) (h1 : ms.newHost u ∈ ms.safraTree)
    (h2 : ms.newHost u ∈ Tree.maxLower (ms.next na a).trim.safraTree) : False := by
  refine Set.not_forall_le_ncard_mem (K := Tree.kidsAt ms.safraTree (ms.host u)) ?_
    fun j hj ↦ ?_
  · refine (finite_range fun v : ms.states ↦ (ms.host v).getD (ms.host u).length 0).subset ?_
    rintro j ⟨_, ⟨v, rfl⟩, r, hr⟩
    exact ⟨v, by simp [← hr]⟩
  rcases hj.lt_or_eq with hj | rfl
  · have hjT := Tree.maxLower_isLower _ ⟨_, Tree.mem_of_append h2⟩ hj.le h2
    rcases ms.mem_next_trim_safraTree na a (Tree.maxLower_le _ hjT) with h | ⟨v, hv⟩
    · exact h
    · obtain ⟨hpv, hjv⟩ := append_inj' hv rfl
      rw [singleton_inj.mp hjv, ← hpv] at hj
      exact absurd hj (lt_irrefl _)
  · exact h1

/-- If `s'` is accepting, its next host is `DeepLeft` of the kid host of any predecessor. -/
theorem next_host_deepLeft_newHost [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {s s' : State} (h : s ∈ ms.states)
    (h' : s' ∈ (ms.next na a).states) (htr : na.Tr s a s') (hacc : s' ∈ na.accept) :
    DeepLeft ((ms.next na a).host ⟨s', h'⟩) (ms.newHost ⟨s, h⟩) :=
  le_deepLeftMin _ (ms.nextHosts_finite na a s') ⟨s, htr, h, .inr ⟨hacc, rfl⟩⟩

/-- The next host of `s'` is `DeepLeft` of the host of any predecessor. -/
theorem next_host_deepLeft [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {s s' : State} (h : s ∈ ms.states)
    (h' : s' ∈ (ms.next na a).states) (htr : na.Tr s a s') :
    DeepLeft ((ms.next na a).host ⟨s', h'⟩) (ms.host ⟨s, h⟩) := by
  by_cases hacc : s' ∈ na.accept
  · exact deepLeft_trans (ms.next_host_deepLeft_newHost na a h h' htr hacc)
      (Or.inl (prefix_append _ _))
  · exact le_deepLeftMin _ (ms.nextHosts_finite na a s') ⟨s, htr, h, .inl ⟨hacc, rfl⟩⟩

/-- The host of `s'` after a `step` is related to the host of its predecessor `s`
as required by `ForwardStep`. -/
theorem step_forward_host [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) {s s' : State} (h : s ∈ ms.states) (h' : s' ∈ (ms.step na a).states)
    (htr : na.Tr s a s') :
    (DeepLeft ((ms.step na a).host ⟨s', h'⟩) (ms.host ⟨s, h⟩) ∧
        (s' ∈ na.accept → (ms.step na a).host ⟨s', h'⟩ ≠ ms.host ⟨s, h⟩)) ∨
      ((ms.step na a).host ⟨s', h'⟩ <+: ms.host ⟨s, h⟩ ∧
        (ms.step na a).host ⟨s', h'⟩ ∈ (ms.step na a).accept) := by
  rw [step_host, step_accept]
  have hm := ms.next_host_deepLeft na a h h' htr
  have htm := (ms.next na a).trimHost_prefix ((ms.next na a).host ⟨s', h'⟩)
  rcases (ms.next na a).trimHost_spec ((ms.next na a).host ⟨s', h'⟩) with ⟨ht, -⟩ | ⟨-, hnot, -⟩
  · -- the host of `s'` is not trimmed
    rw [ht]
    refine Or.inl ⟨deepLeft_trans (Tree.packPath_deepLeft _ _) hm, fun hacc heq ↦ ?_⟩
    have hd := Tree.packPath_deepLeft (ms.next na a).trim.safraTree ((ms.next na a).host ⟨s', h'⟩)
    rw [heq] at hd
    rcases deepLeft_trans hd (ms.next_host_deepLeft_newHost na a h h' htr hacc) with hp | ⟨-, hnp⟩
    · exact absurd hp.length_le (by simp)
    · exact hnp (prefix_append _ _)
  · -- the host of `s'` is trimmed and the result becomes an accepting node
    have hacc := mem_image_of_mem (Tree.packPath (ms.next na a).trim.safraTree)
      ((ms.next na a).trimHost_mem_trimmedHosts ⟨s', h'⟩ hnot)
    refine or_iff_not_imp_right.mpr fun hn ↦ ⟨?_, fun _ heq ↦ hn ⟨heq ▸ prefix_refl _, hacc⟩⟩
    rcases prefix_deepLeft htm hm with htx | htx
    · rcases Tree.packPath_deepLeft (ms.next na a).trim.safraTree
        ((ms.next na a).trimHost ((ms.next na a).host ⟨s', h'⟩)) with hp | hlo
      · exact absurd ⟨hp.eq_of_length (by simp [Tree.packPath_length]) ▸ htx, hacc⟩ hn
      · exact Or.inr (hlo.right_is_prefix_leftOf htx)
    · exact deepLeft_trans (Tree.packPath_deepLeft _ _) htx

/-- The common prefixes of the hosts of `s` and `s'` across a `step` are in the stable tree. -/
theorem step_forward_stable [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {s s' : State} (h : s ∈ ms.states)
    (h' : s' ∈ (ms.step na a).states) (htr : na.Tr s a s') :
    ∀ y, y <+: ms.host ⟨s, h⟩ → y <+: (ms.step na a).host ⟨s', h'⟩ →
      y ∈ (ms.step na a).stableTree := by
  rw [step_host, step_stableTree]
  intro y hyx hyt
  obtain ⟨z, hzt, rfl⟩ := Tree.exists_packPath_eq_of_prefix _ hyt
  have hzy : z = Tree.packPath (ms.next na a).trim.safraTree z :=
    deepLeft_antisymm
      (prefix_deepLeft_has_prefix (hzt.trans ((ms.next na a).trimHost_prefix _))
        (ms.next_host_deepLeft na a h h' htr) hyx (Tree.packPath_length _ z).symm)
      (Tree.packPath_deepLeft _ z)
  rw [← hzy]
  exact Tree.packFixed_le_maxLower _
    ⟨Tree.mem_of_prefix hzt ((ms.next na a).trim.host_mem_safraTree ⟨s', h'⟩), hzy.symm⟩

/-- Every prefix of the host of `s'` after a `step` that is an old node and in the stable tree
comes from a predecessor `s` of `s'` as required by `BackwardStep`. -/
theorem step_backward_exists [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {s' : State} (h' : s' ∈ (ms.step na a).states)
    {x : List ℕ} (hx : x ∈ ms.safraTree) (hxs : x ∈ (ms.step na a).stableTree)
    (hxh : x <+: (ms.step na a).host ⟨s', h'⟩) :
    ∃ s, ∃ h : s ∈ ms.states, na.Tr s a s' ∧ x <+: ms.host ⟨s, h⟩ ∧
      (x = ms.host ⟨s, h⟩ → s' ∉ na.accept →
        x = (ms.step na a).host ⟨s', h'⟩ ∧ x ∉ (ms.step na a).accept) := by
  rw [step_stableTree] at hxs
  rw [step_host] at hxh ⊢
  rw [step_accept]
  have hxT := Tree.maxLower_le _ hxs
  have hxfix := Tree.packPath_eq_self_of_isLower (Tree.maxLower_le _) (Tree.maxLower_isLower _) hxs
  have htm := (ms.next na a).trimHost_prefix ((ms.next na a).host ⟨s', h'⟩)
  -- `x` is a prefix of the trimmed host of `s'`, since `packPath` fixes `x` and is injective
  have hxt : x <+: (ms.next na a).trimHost ((ms.next na a).host ⟨s', h'⟩) := by
    obtain ⟨z, hzt, hz⟩ := Tree.exists_packPath_eq_of_prefix _ hxh
    refine Tree.packPath_injOn _ (Tree.mem_of_prefix hzt ?_) hxT (hz.trans hxfix.symm) ▸ hzt
    exact (ms.next na a).trim.host_mem_safraTree ⟨s', h'⟩
  -- the host of `s'` comes from some predecessor `s` of `s'`
  obtain ⟨s, htr, hs, hc⟩ := deepLeftMin_mem _ (ms.nextHosts_finite na a s')
    (ms.nextHosts_nonempty na a s' h')
  refine ⟨s, hs, htr, ?_⟩
  rcases hc with ⟨-, hm⟩ | ⟨hacc, hm⟩
  · have hm : (ms.next na a).host ⟨s', h'⟩ = ms.host ⟨s, hs⟩ := hm
    refine ⟨hm ▸ hxt.trans htm, fun heq _ ↦ ?_⟩
    have hxm := heq.trans hm.symm
    have htx := hxt.eq_of_length (le_antisymm hxt.length_le (hxm ▸ htm.length_le))
    refine ⟨hxfix.symm.trans (congrArg _ htx), ?_⟩
    rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl, hne⟩, hyx⟩
    have hyx' := Tree.packPath_injOn _ ((ms.next na a).trim.host_mem_safraTree u) hxT
      (hyx.trans hxfix.symm)
    rcases (ms.next na a).trimHost_spec ((ms.next na a).host u) with ⟨h1, -⟩ | ⟨-, hnot, -⟩
    · exact hne h1.symm
    · exact hnot ⟨⟨s', h'⟩, hxm.symm.trans hyx'.symm⟩
  · have hm : (ms.next na a).host ⟨s', h'⟩ = ms.newHost ⟨s, hs⟩ := hm
    refine ⟨?_, fun _ hna ↦ absurd hacc hna⟩
    rcases prefix_concat_iff.mp (hm ▸ hxt.trans htm) with hxe | hxp
    · subst hxe
      exact (ms.newHost_not_mem na a _ hx hxs).elim
    · exact hxp

end MacroState

def macroStart (na : NA.Buchi State Symbol) : MacroState State where
  states := na.start
  host _ := []
  stableTree := ⊥
  accept := ∅

theorem macroStart_wellFormed (na : NA.Buchi State Symbol) : (macroStart na).WellFormed where
  safraTree_isLower := by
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

theorem MacroState.step_forward [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) : ForwardStep na (macroDA na) ms a := by
  intro s s' h h' htr
  exact ⟨ms.step_forward_host na a h h' htr, ms.step_forward_stable na a h h' htr⟩

theorem MacroState.step_backward [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) : BackwardStep na (macroDA na) ms a :=
  fun h' _ hx hxs hxh ↦ ms.step_backward_exists na a h' hx hxs hxh

theorem safraSpec_macroDA [Finite State] (na : NA.Buchi State Symbol) :
    SafraSpec na (macroDA na) where
  start_states := rfl
  start_wellFormed := macroStart_wellFormed na
  tr_states _ _ := rfl
  tr_wellFormed ms a := (ms.next na a).trim_pack_wellFormed
  tr_forward ms a := ms.step_forward na a
  tr_backward ms a := ms.step_backward na a
  pairs := rfl

end Cslib.SafraConstruction
