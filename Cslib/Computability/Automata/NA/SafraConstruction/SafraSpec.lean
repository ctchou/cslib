/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.NA.SafraConstruction.Tree
public import Cslib.Foundations.Semantics.LTS.SetImage
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Specification of the Safra construction

-/

@[expose] public section

namespace Cslib.SafraConstruction

variable {State Symbol : Type*}

open Descriptive List Set Automata

structure MacroState (State : Type*) where
  states : Set State
  host : states → List ℕ
  accept : Set (List ℕ)
  stableTree : tree ℕ

namespace MacroState

def safraTree (ms : MacroState State) : tree ℕ :=
  treeOf (range ms.host)

structure WellFormed (ms : MacroState State) : Prop where
  safraTree_orderd : Tree.Ordered ms.safraTree
  host_surjOn_safraTree : SurjOn ms.host univ ms.safraTree.val
  accept_leaves : ms.accept ⊆ Tree.leaves ms.safraTree
  stableTree_le_safraTree : ms.stableTree ≤ ms.safraTree

theorem host_mem_safraTree (ms : MacroState State) (s : ms.states) : ms.host s ∈ ms.safraTree :=
  ⟨ms.host s, ⟨s, rfl⟩, prefix_refl _⟩

theorem leaf_prefix_eq_self (ms : MacroState State) {x : List ℕ} {s : State}
    (hs : s ∈ ms.states) (hl : x ∈ Tree.leaves ms.safraTree) (hp : x <+: ms.host ⟨s, hs⟩) :
    ms.host ⟨s, hs⟩ = x := by
  obtain ⟨r, hr⟩ := hp
  cases r with
  | nil => simpa using hr.symm
  | cons k r =>
    have hk : k ∈ Tree.kidsAt ms.safraTree x :=
      ⟨_, ⟨⟨s, hs⟩, rfl⟩, ⟨r, by simp [← hr]⟩⟩
    have hleaf' : Tree.kidsAt ms.safraTree x = ∅ := hl.2
    simp [hleaf'] at hk

theorem safraTree_finite [Finite State] (ms : MacroState State) (hwf : ms.WellFormed) :
    Tree.Finite ms.safraTree :=
  (finite_range ms.host).subset fun _ hy => by
    obtain ⟨z, -, rfl⟩ := hwf.host_surjOn_safraTree hy
    exact ⟨z, rfl⟩

theorem safraTree_size_bound [Finite State] (ms : MacroState State) (hwf : ms.WellFormed) :
    ms.safraTree.val.ncard ≤ Nat.card State :=
  calc ms.safraTree.val.ncard
    _ ≤ (ms.host '' univ).ncard :=
      ncard_le_ncard hwf.host_surjOn_safraTree (toFinite _)
    _ ≤ (univ : Set ms.states).ncard := ncard_image_le (toFinite _)
    _ = Nat.card ms.states := ncard_univ _
    _ ≤ Nat.card State := Nat.card_mono (toFinite _) (subset_univ _) |>.trans_eq Nat.card_univ

theorem length_le_of_nodup [Finite State] (ms : MacroState State) (hwf : ms.WellFormed)
    {L : List (List ℕ)} (hL : L.Nodup) (hm : ∀ y ∈ L, y ∈ ms.safraTree) :
    L.length ≤ Nat.card State :=
  (Nodup.length_le_ncard hL (ms.safraTree_finite hwf) hm).trans (ms.safraTree_size_bound hwf)

/-- Every node of the Safra tree is shorter than the number of states. -/
theorem length_lt_of_mem_safraTree [Finite State] (ms : MacroState State) (hwf : ms.WellFormed)
    {x : List ℕ} (hx : x ∈ ms.safraTree) : x.length < Nat.card State := by
  have hL : ((range (x.length + 1)).map (x.take ·)).Nodup := by
    refine Nodup.map_on (fun i hi j hj hij => ?_) nodup_range
    have := congrArg length hij
    simp only [List.mem_range] at hi hj
    simp only [length_take] at this
    lia
  have := ms.length_le_of_nodup hwf hL (by
    simp only [mem_map]
    rintro _ ⟨i, -, rfl⟩
    exact Tree.mem_of_prefix (take_prefix i x) hx)
  simp only [length_map, length_range] at this
  lia

/-- Every entry of a node of the Safra tree is less than the number of states. -/
theorem lt_of_mem_safraTree [Finite State] (ms : MacroState State) (hwf : ms.WellFormed)
    {x : List ℕ} (hx : x ∈ ms.safraTree) {i : ℕ} (hi : i ∈ x) : i < Nat.card State := by
  obtain ⟨y, z, rfl⟩ := append_of_mem hi
  have hyi : y ++ [i] ∈ ms.safraTree :=
    Tree.mem_of_prefix ⟨z, by simp⟩ hx
  have hy : y ∈ ms.safraTree := Tree.mem_of_append hyi
  have hL : ((range (i + 1)).map (y ++ [·])).Nodup :=
    nodup_range.map fun j k hjk => by simpa using hjk
  have := ms.length_le_of_nodup hwf hL (by
    simp only [mem_map, List.mem_range]
    rintro _ ⟨j, hj, rfl⟩
    exact hwf.safraTree_orderd ⟨y, hy⟩ (show j ≤ i by lia) hyi)
  simp only [length_map, length_range] at this
  lia

/-- Lists of length less than `N` all of whose entries are less than `N`. -/
def boundedLists (N : ℕ) : Set (List ℕ) :=
  {x | x.length < N ∧ ∀ i ∈ x, i < N}

theorem boundedLists_finite (N : ℕ) : (boundedLists N).Finite := by
  refine ((List.finite_length_lt (Fin N) N).image (List.map Fin.val)).subset ?_
  rintro x ⟨hlen, hlt⟩
  refine ⟨x.pmap Fin.mk hlt, by simpa using hlen, ?_⟩
  simp [map_pmap]

/-- Every node of the Safra tree of a well-formed macro state is a bounded list. -/
theorem mem_boundedLists [Finite State] (ms : MacroState State) (hwf : ms.WellFormed)
    {x : List ℕ} (hx : x ∈ ms.safraTree) : x ∈ boundedLists (Nat.card State) :=
  ⟨ms.length_lt_of_mem_safraTree hwf hx, fun _ hi => ms.lt_of_mem_safraTree hwf hx hi⟩

/-- There are only finitely many well-formed macro states. -/
theorem wellFormed_macroState_finite [Finite State] :
    { ms : MacroState State | ms.WellFormed}.Finite := by
  classical
  let B := boundedLists (Nat.card State)
  have hB : B.Finite := boundedLists_finite _
  let f : MacroState State →
      Set State × (State → Option (List ℕ)) × Set (List ℕ) × Set (List ℕ) :=
    fun ms => (ms.states, fun s => if h : s ∈ ms.states then some (ms.host ⟨s, h⟩) else none,
      ms.accept, ms.stableTree.val)
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (finite_univ.prod ((Set.Finite.pi (t := fun _ => insert none (some '' B))
      fun _ => (hB.image _).insert none).prod
      (hB.finite_subsets.prod hB.finite_subsets))).subset ?_
    rintro _ ⟨ms, hwf, rfl⟩
    refine ⟨trivial, fun s _ => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [f]
      split_ifs with h
      · exact Or.inr ⟨_, ms.mem_boundedLists hwf (ms.host_mem_safraTree ⟨s, h⟩), rfl⟩
      · exact Or.inl rfl
    · exact ms.mem_boundedLists hwf (hwf.accept_leaves hx).1
    · exact ms.mem_boundedLists hwf (hwf.stableTree_le_safraTree hx)
  · rintro ⟨st1, h1, a1, t1⟩ - ⟨st2, h2, a2, t2⟩ - heq
    simp only [f, Prod.mk.injEq] at heq
    obtain ⟨rfl, hh, rfl, ht⟩ := heq
    obtain rfl : h1 = h2 := funext fun ⟨s, hs⟩ => by
      simpa [hs] using congrFun hh s
    obtain rfl : t1 = t2 := Subtype.ext ht
    rfl

end MacroState

structure SafraSpec (na : NA.Buchi State Symbol) (mda : DA.Rabin (MacroState State) Symbol) :
    Prop where
  start_states : mda.start.states = na.start
  start_wf : mda.start.WellFormed
  --
  tr_states : ∀ ms a, (mda.tr ms a).states = na.setImage ms.states a
  tr_wf : ∀ ms a, (mda.tr ms a).WellFormed
  tr_forward : ∀ ms a, let ms' := mda.tr ms a
    ∀ s s' (h : s ∈ ms.states) (h' : s' ∈ ms'.states), na.Tr s a s' →
    let x := ms.host ⟨s, h⟩
    let x' := ms'.host ⟨s', h'⟩
    ( (DeepLeft x' x ∧ (s' ∈ na.accept → x' ≠ x)) ∨
      (x' <+: x ∧ x' ∈ ms'.accept) ) ∧
    (∀ y, y <+: x → y <+: x' → y ∈ ms'.stableTree)
  tr_backward : ∀ ms a, let ms' := mda.tr ms a
    ∀ s' (h' : s' ∈ ms'.states),
    ∀ x, x ∈ ms.safraTree → x ∈ ms'.stableTree → x <+: ms'.host ⟨s', h'⟩ →
      ∃ s, ∃ h : s ∈ ms.states, na.Tr s a s' ∧ x <+: ms.host ⟨s, h⟩ ∧
        ( (x ≠ ms'.host ⟨s', h'⟩ ∨ x ∈ ms'.accept) →
          (x ≠ ms.host ⟨s, h⟩ ∨ s' ∈ na.accept) )
  --
  pairs : mda.pairs = range fun x : List ℕ => ({ms | x ∈ ms.accept}, {ms | x ∉ ms.stableTree})

variable {na : NA.Buchi State Symbol} {mda : DA.Rabin (MacroState State) Symbol}

theorem macro_mtr_wellFormed (hs : SafraSpec na mda) (ms : MacroState State) (as : List Symbol)
    (h : ms.WellFormed) : (mda.mtr ms as).WellFormed := by
  induction as generalizing ms with
  | nil => exact h
  | cons a as ih => exact ih (mda.tr ms a) (hs.tr_wf ms a)

theorem macro_mtr_states (hs : SafraSpec na mda) (ms : MacroState State) (as : List Symbol) :
    (mda.mtr ms as).states = foldl na.setImage ms.states as := by
  induction as generalizing ms with
  | nil => rfl
  | cons a as ih =>
    rw [foldl_cons, ← hs.tr_states]
    exact ih (ms := mda.tr ms a)

end Cslib.SafraConstruction

namespace Cslib.LTS

variable {State Symbol : Type*}

def reachableFrom (lts : LTS State Symbol) (s : State) : Set State :=
  {s' | lts.CanReach s s'}

/-- If infinitely many states are reachable from `s` in an image-finite LTS with finitely many
labels, then `s` has a successor from which infinitely many states are reachable. -/
theorem exists_tr_reachableFrom_infinite [Finite Symbol] (lts : LTS State Symbol)
    [lts.ImageFinite] {s : State} (h : (lts.reachableFrom s).Infinite) :
    ∃ μ t, lts.Tr s μ t ∧ (lts.reachableFrom t).Infinite := by
  by_contra! hfin
  refine h (((Set.finite_singleton s).union (Set.finite_iUnion fun μ ↦
    (Set.toFinite (lts.image s μ)).biUnion fun t ht ↦ hfin μ t ht)).subset ?_)
  rintro u ⟨μs, hmtr⟩
  cases hmtr with
  | refl => exact Or.inl rfl
  | stepL htr hmtr => exact Or.inr (Set.mem_iUnion.mpr ⟨_, Set.mem_biUnion htr ⟨_, hmtr⟩⟩)

/-- König's lemma: if infinitely many states are reachable from `init` in an image-finite LTS
with finitely many labels, then there is an infinite execution starting from `init`. -/
theorem konig_weak [Finite Symbol] (lts : LTS State Symbol) [lts.ImageFinite]
    (init : State) (hinfinite : (lts.reachableFrom init).Infinite) :
    ∃ (states : ωSequence State) (labels : ωSequence Symbol),
      lts.OmegaExecution states labels ∧ states 0 = init := by
  let S := {s // (lts.reachableFrom s).Infinite}
  have step (s : S) := lts.exists_tr_reachableFrom_infinite s.property
  let ss (n : ℕ) : S := Nat.rec (motive := fun _ ↦ S) ⟨init, hinfinite⟩
    (fun _ s ↦ ⟨(step s).choose_spec.choose, (step s).choose_spec.choose_spec.right⟩) n
  exact ⟨⟨fun n ↦ (ss n).val⟩, ⟨fun n ↦ (step (ss n)).choose⟩,
    fun n ↦ (step (ss n)).choose_spec.choose_spec.left, rfl⟩

end Cslib.LTS
