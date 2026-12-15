/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.SafraConstruction.SafraSpec

/-! # Implementation of the Safra construction

The Safra construction converts a nondeterministic Büchi automaton into a deterministic
Rabin automaton, which is also called the macro automaton.  This file describes this construction
and proves that these two automata satisfy `SafraSpec`.  The transition function of the
macro automaton consists of three sub-steps:
* `next`, which computes the set of next states as in the subset construction, assigns
  a candiate Safra tree path for each transition of `na`, and selects the minimum `DeepLeft`
  path for each next state as its host.
* `trim`, which collapses the new Safra tree to establish `WellFormed.host_surjOn_safraTree`
  and collects accepting paths satisfying `WellFormed.accept_leaves`.
* `pack`, which packs the SafraTree to establish `WellFormed.safraTree_isLower` and
  computes the `stableTree` satisfying `WellFormed.stableTree_le_safraTree`.
-/

@[expose] public section

namespace Cslib.SafraConstruction

open Descriptive List Set Automata

variable {State Symbol : Type*}

namespace MacroState

/-! Sub-step `next`. -/

/-- `ms.newKid s` returns the path to a new kid of `ms.host s` that is to the right of
all its existing kids. -/
noncomputable abbrev newKid (ms : MacroState State) (s : ms.states) : List ℕ :=
  let host := ms.host s
  host ++ [(Tree.kidsAt ms.safraTree host).ncard]

/-- A new kid of a `WellFormed` macro state is not a node of its Safra tree. -/
theorem newKid_not_mem_safraTree [Finite State] (ms : MacroState State) (hwf : ms.WellFormed)
    (s : ms.states) : ms.newKid s ∉ ms.safraTree := by
  intro h
  refine not_forall_le_ncard_mem (Tree.kidsAt ms.safraTree (ms.host s)) ?_
    fun j hj ↦ hwf.safraTree_isLower.concat_mem_of_le h hj
  refine (finite_range fun v : ms.states ↦ (ms.host v).getD (ms.host s).length 0).subset ?_
  rintro j ⟨_, ⟨v, rfl⟩, r, hr⟩
  exact ⟨v, by simp [← hr]⟩

/-- `ms.nextHosts na a s'` is the set of all candidate Safra tree paths that a state `s'`
that is a possible `na` next-state of a state `s ∈ ms.states` may have.  Basically `s'`
inherits the host path of `s` if `s'` is not an accepting state, but otherwise becomes
a new kid of that host. -/
def nextHosts (ms : MacroState State) (na : NA.Buchi State Symbol) (a : Symbol)
    (s' : State) : Set (List ℕ) :=
  { x : List ℕ | ∃ s, na.Tr s a s' ∧
    ∃ h : s ∈ ms.states,
      (s' ∉ na.accept ∧ x = ms.host ⟨s, h⟩) ∨
      (s' ∈ na.accept ∧ x = ms.newKid ⟨s, h⟩) }

/-- `ms.nextHosts na a s'` is nonempty if `s'` is a possible `na` next-state of
a state `s ∈ ms.states`. -/
theorem nextHosts_nonempty (ms : MacroState State) (na : NA.Buchi State Symbol) (a : Symbol)
    (s' : State) (h : s' ∈ na.setImage ms.states a) : (ms.nextHosts na a s').Nonempty := by
  obtain ⟨s, hs, htr⟩ := LTS.mem_setImage.mp h
  by_cases hacc : s' ∈ na.accept
  · exact ⟨ms.newKid ⟨s, hs⟩, s, htr, hs, .inr ⟨hacc, rfl⟩⟩
  · exact ⟨ms.host ⟨s, hs⟩, s, htr, hs, .inl ⟨hacc, rfl⟩⟩

/-- `ms.nextHosts na a s'` is finite if `na` has only finitely many states. -/
theorem nextHosts_finite [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) (s' : State) : (ms.nextHosts na a s').Finite := by
  refine ((finite_range ms.host).union
    (finite_range fun s : ms.states => ms.newKid s)).subset ?_
  rintro x ⟨s, -, hs, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩
  · exact .inl ⟨⟨s, hs⟩, rfl⟩
  · exact .inr ⟨⟨s, hs⟩, rfl⟩

/-- `minNextHost` selects the minimum path from `nextHosts` according to the `DeepLeft` order. -/
noncomputable def minNextHost [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) (s' : na.setImage ms.states a) : List ℕ :=
  let hfin := ms.nextHosts_finite na a s'.val
  let hne := ms.nextHosts_nonempty na a s'.val s'.property
  deepLeftMin _ hfin hne

/-- `ms.next na a` is the first sub-step in the transition of the macro automaton.
It computes the set of next states as in the subset construction and keeps only a single
`minNextHost` as the host for each next state. It may also destroy `WellFormed`-ness of
the macro state, which will be re-established by the `trim` and `pack` sub-steps below. -/
noncomputable def next [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) : MacroState State where
  states := na.setImage ms.states a
  host := ms.minNextHost na a
  accept := ms.accept
  stableTree := ms.stableTree

/-! Sub-step `trim`. -/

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

/-- `ms.trim na a` is the second sub-step in the transition of the macro automaton. Its ultimate
effect is to establish `WellFormed.host_surjOn_safraTree` and `WellFormed.accept_leaves`. -/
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

/-! Sub-step `pack`. -/

/-- `ms.pack na a` is the third and last sub-step in the transition of the macro automaton.
It establishes `WellFormed.safraTree_isLower` and `WellFormed.stableTree_le_safraTree`. -/
noncomputable def pack (ms : MacroState State) : MacroState State where
  states := ms.states
  host := Tree.packPath ms.safraTree ∘ ms.host
  accept := Tree.packPath ms.safraTree '' ms.accept
  stableTree := Tree.maxLower ms.safraTree

/-- The paths of the Safra tree after packing are the packed paths of the Safra tree. -/
theorem pack_mem_safraTree (ms : MacroState State) {x : List ℕ} :
    x ∈ ms.pack.safraTree ↔ ∃ z ∈ ms.safraTree, Tree.packPath ms.safraTree z = x := by
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, hx⟩
    obtain ⟨z, hz, rfl⟩ := Tree.exists_packPath_eq_of_prefix _ hx
    exact ⟨z, ⟨_, ⟨t, rfl⟩, hz⟩, rfl⟩
  · rintro ⟨z, ⟨_, ⟨t, rfl⟩, hz⟩, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, Tree.packPath_prefix _ hz⟩

/-- `ms.pack` packs the Safra tree. -/
theorem pack_safraTree (ms : MacroState State) :
    ms.pack.safraTree = Tree.pack (ms.safraTree) := by
  ext x
  exact ms.pack_mem_safraTree

/-- The effect of trimming followed by packing on `host`. -/
theorem trim_pack_host (ms : MacroState State) {s' : State} (h' : s' ∈ ms.trim.pack.states) :
    ms.trim.pack.host ⟨s', h'⟩ =
      Tree.packPath ms.trim.safraTree (ms.trimHost (ms.host ⟨s', h'⟩)) :=
  rfl

/-- The effect of trimming followed by packing on `accept`. -/
theorem trim_pack_accept (ms : MacroState State) :
    ms.trim.pack.accept = Tree.packPath ms.trim.safraTree '' ms.trimmedHosts :=
  rfl

/-- The effect of trimming followed by packing on `safraTree`. -/
theorem trim_pack_stableTree (ms : MacroState State) :
    ms.trim.pack.stableTree = Tree.maxLower ms.trim.safraTree :=
  rfl

/-- Trimming followed by packing always yields a `WellFormed` macro state. -/
theorem trim_pack_wellFormed (ms : MacroState State) : ms.trim.pack.WellFormed where
  safraTree_isLower :=
    ms.trim.pack_safraTree ▸ Tree.pack_isLower _
  host_surjOn_safraTree := by
    intro x hx
    obtain ⟨z, ⟨_, ⟨t, rfl⟩, hz⟩, rfl⟩ := ms.trim.pack_mem_safraTree.1 hx
    obtain ⟨u, hu⟩ := ms.trim_host_prefix_mem_range t hz
    exact ⟨u, trivial, congrArg _ hu⟩
  accept_leaves := by
    rw [trim_pack_accept, pack_safraTree]
    exact image_subset_iff.mpr fun _ hy ↦
      Tree.packPath_leaves _ (ms.trim_accept_leaves_safraTree hy)
  stableTree_le_safraTree :=
    ms.trim.pack_safraTree ▸ Tree.maxLower_le_pack _

/-! Macro `step`. -/

/-- The transition step of the macro automaton. -/
noncomputable def step [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) : MacroState State :=
  (ms.next na a).trim.pack

/-- If `s'` is accepting, its next host is `DeepLeft` of the kid host of any predecessor. -/
theorem next_host_deepLeft_newKid [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {s s' : State} (h : s ∈ ms.states)
    (h' : s' ∈ (ms.next na a).states) (htr : na.Tr s a s') (hacc : s' ∈ na.accept) :
    DeepLeft ((ms.next na a).host ⟨s', h'⟩) (ms.newKid ⟨s, h⟩) :=
  deepLeftMin_le _ (ms.nextHosts_finite na a s') ⟨s, htr, h, .inr ⟨hacc, rfl⟩⟩

/-- The next host of `s'` is `DeepLeft` of the host of any predecessor. -/
theorem next_host_deepLeft [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {s s' : State} (h : s ∈ ms.states)
    (h' : s' ∈ (ms.next na a).states) (htr : na.Tr s a s') :
    DeepLeft ((ms.next na a).host ⟨s', h'⟩) (ms.host ⟨s, h⟩) := by
  by_cases hacc : s' ∈ na.accept
  · exact deepLeft_trans (ms.next_host_deepLeft_newKid na a h h' htr hacc)
      (Or.inl (prefix_append _ _))
  · exact deepLeftMin_le _ (ms.nextHosts_finite na a s') ⟨s, htr, h, .inl ⟨hacc, rfl⟩⟩

/-- How the hosts of two states satisfying `na.Tr s a s'` are related in their macro states:
either the host moves to the `DeepLeft` and cannot stay unchanged if `s'` is accepting,
or the host is trimmed to an accepting path in the next macro state. -/
theorem step_forward_host [Finite State] (ms : MacroState State) (na : NA.Buchi State Symbol)
    (a : Symbol) {s s' : State} (h : s ∈ ms.states) (h' : s' ∈ (ms.step na a).states)
    (htr : na.Tr s a s') :
    let (x, x') := (ms.host ⟨s, h⟩, (ms.step na a).host ⟨s', h'⟩)
    (DeepLeft x' x ∧ (s' ∈ na.accept → x' ≠ x)) ∨
    (x' <+: x ∧ x' ∈ (ms.step na a).accept) := by
  unfold step at h' ⊢
  rw [trim_pack_host, trim_pack_accept]
  have hm := ms.next_host_deepLeft na a h h' htr
  have htm := (ms.next na a).trimHost_prefix ((ms.next na a).host ⟨s', h'⟩)
  rcases (ms.next na a).trimHost_spec ((ms.next na a).host ⟨s', h'⟩) with ⟨ht, -⟩ | ⟨-, hnot, -⟩
  · -- the host of `s'` is not trimmed
    rw [ht]
    refine Or.inl ⟨deepLeft_trans (Tree.packPath_deepLeft _ _) hm, fun hacc heq ↦ ?_⟩
    have hd := Tree.packPath_deepLeft (ms.next na a).trim.safraTree ((ms.next na a).host ⟨s', h'⟩)
    rw [heq] at hd
    rcases deepLeft_trans hd (ms.next_host_deepLeft_newKid na a h h' htr hacc) with hp | ⟨-, hnp⟩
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

/-- Any common prefix of the hosts of two states satisfying `na.Tr s a s'` is in the stable tree
of the next macro state. -/
theorem step_forward_stable_prefix [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) {s s' : State} (h : s ∈ ms.states)
    (h' : s' ∈ (ms.step na a).states) (htr : na.Tr s a s') :
    ∀ y, y <+: ms.host ⟨s, h⟩ → y <+: (ms.step na a).host ⟨s', h'⟩ →
      y ∈ (ms.step na a).stableTree := by
  unfold step at h' ⊢
  rw [trim_pack_host, trim_pack_stableTree]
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

/-- Every prefix of the host of `s'` after a `step` that is an old path and in the stable tree
comes from a predecessor `s` of `s'` as required by `BackwardStep`. -/
theorem step_backward_exists [Finite State] (ms : MacroState State)
    (na : NA.Buchi State Symbol) (a : Symbol) (hwf : ms.WellFormed) {s' : State}
    (h' : s' ∈ (ms.step na a).states) {x : List ℕ} (hx : x ∈ ms.safraTree)
    (hxs : x ∈ (ms.step na a).stableTree) (hxh : x <+: (ms.step na a).host ⟨s', h'⟩) :
    ∃ s, ∃ h : s ∈ ms.states, na.Tr s a s' ∧ x <+: ms.host ⟨s, h⟩ ∧
      (x = ms.host ⟨s, h⟩ → s' ∉ na.accept →
        x = (ms.step na a).host ⟨s', h'⟩ ∧ x ∉ (ms.step na a).accept) := by
  unfold step at h' hxs hxh ⊢
  rw [trim_pack_stableTree] at hxs
  rw [trim_pack_host] at hxh ⊢
  rw [trim_pack_accept]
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
  · have hm : (ms.next na a).host ⟨s', h'⟩ = ms.newKid ⟨s, hs⟩ := hm
    refine ⟨?_, fun _ hna ↦ absurd hacc hna⟩
    rcases prefix_concat_iff.mp (hm ▸ hxt.trans htm) with hxe | hxp
    · subst hxe
      exact absurd hx (ms.newKid_not_mem_safraTree hwf _)
    · exact hxp

end MacroState

end Cslib.SafraConstruction

/-! macro automaton construction. -/

namespace Cslib.Automata.NA.Buchi

open List Set SafraConstruction

variable {State Symbol : Type*}

/-- The start state of the macro automaton. -/
def toMacroStart (na : NA.Buchi State Symbol) : MacroState State where
  states := na.start
  host _ := []
  stableTree := ⊥
  accept := ∅

/-- The start state of the macro automaton is `WellFormed`.. -/
theorem macroStart_wellFormed (na : NA.Buchi State Symbol) : na.toMacroStart.WellFormed where
  safraTree_isLower := by
    rintro x a b - ⟨_, ⟨s, rfl⟩, hx⟩
    exact absurd (prefix_nil.mp hx) (by simp)
  host_surjOn_safraTree := by
    rintro x ⟨_, ⟨s, rfl⟩, hx⟩
    exact ⟨s, trivial, (prefix_nil.mp hx).symm⟩
  accept_leaves := empty_subset _
  stableTree_le_safraTree := bot_le

/-- Constructing the macro automaton, which is a deterministic Rabin automaton, from
a nondeterministic Büchi automaton `na`. -/
noncomputable def toMacroDA [Finite State] (na : NA.Buchi State Symbol) :
    DA.Rabin (MacroState State) Symbol where
  tr ms a := ms.step na a
  start := na.toMacroStart
  pairs := range fun x : List ℕ => ({ms | x ∈ ms.accept}, {ms | x ∉ ms.stableTree})

/-- The macro automaton so constructed satisfies `SafraSpec`. -/
theorem safraSpec_macroDA [Finite State] (na : NA.Buchi State Symbol) :
    SafraSpec na na.toMacroDA where
  start_states := rfl
  start_wellFormed := na.macroStart_wellFormed
  tr_states _ _ := rfl
  tr_wellFormed ms a := (ms.next na a).trim_pack_wellFormed
  tr_forward ms a _ _ h h' htr :=
    ⟨ms.step_forward_host na a h h' htr, ms.step_forward_stable_prefix na a h h' htr⟩
  tr_backward ms a hwf _ h' _ hx hxs hxh :=
    ms.step_backward_exists na a hwf h' hx hxs hxh
  pairs := rfl

end Cslib.Automata.NA.Buchi
