/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.SafraConstruction.DeepLeft
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Descriptive.Tree

/-! # Additions to the theory of trees in the sense of descriptive set theory

-/

@[expose] public section

namespace Descriptive

open List

variable {α : Type*}

def treeOf (t : Set (List α)) : tree α where
  val := {x | ∃ y ∈ t, x <+: y}
  property := by
    rintro x a ⟨y, hy, hxy⟩
    exact ⟨y, hy, (prefix_append x [a]).trans hxy⟩

namespace Tree

abbrev Finite (T : tree α) : Prop :=
  T.val.Finite

def kidsAt (T : tree α) (x : List α) : Set α :=
  { a | x ++ [a] ∈ T }

def leaves (T : tree α) : Set (List α) :=
  {x | x ∈ T ∧ kidsAt T x = ∅}

def Ordered [LE α] (T : tree α) : Prop :=
  ∀ x : T, IsLowerSet (kidsAt T x)

def maxOrdered [LE α] (T : tree α) : tree α :=
  sSup {T' : tree α | T' ≤ T ∧ Ordered T'}

noncomputable def packPath (T : tree ℕ) : List ℕ → List ℕ
  | [] => []
  | n :: x => {k | k < n ∧ [k] ∈ T}.ncard :: (packPath (subAt T [n]) x)

theorem packPath_length (T : tree ℕ) (x : List ℕ) : (packPath T x).length = x.length := by
  induction x generalizing T with
  | nil => rfl
  | cons n x ih => simp [packPath, ih]

theorem packPath_concat (T : tree ℕ) (y : List ℕ) (n : ℕ) :
    packPath T (y ++ [n]) = packPath T y ++ [{k | k < n ∧ y ++ [k] ∈ T}.ncard] := by
  induction y generalizing T with
  | nil => simp [packPath]
  | cons m y ih => simp [packPath, ih]

theorem packPath_append (T : tree ℕ) (x y : List ℕ) :
    packPath T (x ++ y) = packPath T x ++ packPath (subAt T x) y := by
  induction x generalizing T with
  | nil => rfl
  | cons n x ih =>
    simp only [cons_append, packPath, ih, subAt_append, nil_append]

/-- `packPath` preserves prefixes. -/
theorem packPath_prefix (T : tree ℕ) {z w : List ℕ} (h : z <+: w) :
    packPath T z <+: packPath T w := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨_, (packPath_append T z r).symm⟩

/-- Every prefix of `packPath T y` is `packPath T z` for some prefix `z` of `y`. -/
theorem exists_packPath_eq_of_prefix (T : tree ℕ) {x y : List ℕ} (h : x <+: packPath T y) :
    ∃ z, z <+: y ∧ packPath T z = x := by
  refine ⟨y.take x.length, take_prefix _ _, ?_⟩
  have h1 := packPath_prefix T (take_prefix x.length y)
  have hlen : (packPath T (y.take x.length)).length = x.length := by
    have := h.length_le
    simp only [packPath_length, length_take] at this ⊢
    lia
  exact (prefix_of_prefix_length_le h1 h hlen.le).eq_of_length hlen

/-- Packing moves a node to the left. -/
theorem packPath_deepLeft (T : tree ℕ) (w : List ℕ) : DeepLeft (packPath T w) w := by
  induction w generalizing T with
  | nil => exact deepLeft_refl _
  | cons n w ih =>
    simp only [packPath]
    have hc : {k | k < n ∧ [k] ∈ T}.ncard ≤ n := by
      calc _ ≤ (↑(Finset.range n) : Set ℕ).ncard :=
            Set.ncard_le_ncard (fun k hk => by simpa using hk.1) (Finset.finite_toSet _)
        _ = n := by rw [Set.ncard_coe_finset, Finset.card_range]
    rcases hc.lt_or_eq with h | h
    · refine Or.inr ⟨Lex.rel h, fun hc => ?_⟩
      exact absurd (cons_prefix_cons.mp hc).1 h.ne
    · rw [h]
      rcases ih (subAt T [n]) with hp | ⟨hlt, hnp⟩
      · exact Or.inl (cons_prefix_cons.mpr ⟨rfl, hp⟩)
      · exact Or.inr ⟨Lex.cons hlt, fun hc => hnp (cons_prefix_cons.mp hc).2⟩

/-- `packPath T` is injective on the nodes of `T`. -/
theorem packPath_injOn (T : tree ℕ) {x y : List ℕ} (hx : x ∈ T) (hy : y ∈ T)
    (h : packPath T x = packPath T y) : x = y := by
  induction x generalizing T y with
  | nil =>
    have := congrArg length h
    simp only [length_nil, packPath_length] at this
    exact (eq_nil_of_length_eq_zero this.symm).symm
  | cons n x ih =>
    cases y with
    | nil => simp [packPath] at h
    | cons m y =>
      simp only [packPath, cons.injEq] at h
      obtain ⟨hnm, h⟩ := h
      have key : ∀ {n m : ℕ}, n < m → [n] ∈ T →
          {k | k < n ∧ [k] ∈ T}.ncard < {k | k < m ∧ [k] ∈ T}.ncard := by
        intro n m hlt hn
        refine Set.ncard_lt_ncard ?_ ((Set.finite_lt_nat m).subset fun k hk => hk.1)
        refine ⟨fun k hk => ⟨hk.1.trans hlt, hk.2⟩, fun hsub => ?_⟩
        exact lt_irrefl n (hsub ⟨hlt, hn⟩).1
      obtain rfl : n = m := by
        rcases lt_trichotomy n m with hlt | rfl | hlt
        · exact absurd hnm (key hlt (singleton_mem T hx)).ne
        · rfl
        · exact absurd hnm (key hlt (singleton_mem T hy)).ne'
      rw [ih (subAt T [n]) (by simpa using hx) (by simpa using hy) h]

/-- On an ordered subtree of `T`, `packPath T` is the identity. -/
theorem packPath_eq_self_of_ordered {T T' : tree ℕ} (hle : T' ≤ T) (hord : Ordered T')
    {x : List ℕ} (hx : x ∈ T') : packPath T x = x := by
  induction x using reverseRecOn with
  | nil => rfl
  | append_singleton x n ih =>
    have hset : {k | k < n ∧ x ++ [k] ∈ T} = ↑(Finset.range n) := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      exact ⟨fun h => h.1, fun hk => ⟨hk, hle (hord ⟨x, mem_of_append hx⟩ hk.le hx)⟩⟩
    rw [packPath_concat, ih (mem_of_append hx), hset, Set.ncard_coe_finset, Finset.card_range]

theorem maxOrdered_le [LE α] (T : tree α) : maxOrdered T ≤ T :=
  sSup_le fun _ h => h.1

theorem maxOrdered_ordered [LE α] (T : tree α) : Ordered (maxOrdered T) := by
  intro x a b hba hxa
  have : x.val ++ [a] ∈ ((maxOrdered T : tree α) : Set (List α)) := hxa
  simp only [maxOrdered] at this
  obtain ⟨_, ⟨T', ⟨hle, hord⟩, rfl⟩, hxa'⟩ := this
  exact le_sSup (show T' ∈ {T' : tree α | T' ≤ T ∧ Ordered T'} from ⟨hle, hord⟩)
    (hord ⟨x, mem_of_append hxa'⟩ hba (show x.val ++ [a] ∈ T' from hxa'))

/-- The nodes of `T` that are fixed by `packPath T`. -/
noncomputable def packFixed (T : tree ℕ) : tree ℕ where
  val := {w | w ∈ T ∧ packPath T w = w}
  property := by
    rintro w a ⟨hw, hp⟩
    rw [packPath_concat] at hp
    exact ⟨mem_of_append hw, (append_inj' hp rfl).1⟩

theorem packFixed_ordered (T : tree ℕ) : Ordered (packFixed T) := by
  intro x a b hba hmem
  set w := x.val
  obtain ⟨hT, hp⟩ : w ++ [a] ∈ T ∧ packPath T (w ++ [a]) = w ++ [a] := hmem
  change w ++ [b] ∈ T ∧ packPath T (w ++ [b]) = w ++ [b]
  rw [packPath_concat] at hp
  obtain ⟨hw, ha⟩ := append_inj' hp rfl
  have ha := singleton_inj.mp ha
  have hall : ∀ k < a, w ++ [k] ∈ T := by
    have hsub : {k | k < a ∧ w ++ [k] ∈ T} ⊆ ↑(Finset.range a) :=
      fun k hk => by simpa using hk.1
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_coe_finset, Finset.card_range, ha])
    intro k hk
    have : k ∈ ({k | k < a ∧ w ++ [k] ∈ T} : Set ℕ) := heq ▸ (by simpa using hk)
    exact this.2
  have hb : w ++ [b] ∈ T := by
    rcases hba.lt_or_eq with h | rfl
    · exact hall b h
    · exact hT
  refine ⟨hb, ?_⟩
  have hset : {k | k < b ∧ w ++ [k] ∈ T} = ↑(Finset.range b) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hall k (hk.trans_le hba)⟩⟩
  rw [packPath_concat, hw, hset, Set.ncard_coe_finset, Finset.card_range]

/-- A node of `T` fixed by `packPath T` belongs to the maximal ordered subtree of `T`. -/
theorem mem_maxOrdered_of_packPath_eq {T : tree ℕ} {x : List ℕ} (hx : x ∈ T)
    (h : packPath T x = x) : x ∈ maxOrdered T :=
  le_sSup (show packFixed T ∈ {T' : tree ℕ | T' ≤ T ∧ Ordered T'} from
    ⟨fun _ h => h.1, packFixed_ordered T⟩) (show x ∈ packFixed T from ⟨hx, h⟩)

noncomputable def pack (T : tree ℕ) : tree ℕ where
  val := packPath T '' T.val
  property := by
    rintro x a ⟨y, hy, hxy⟩
    induction y using reverseRecOn with
    | nil => simp [packPath] at hxy
    | append_singleton y' b _ =>
      have hz := packPath_append T y' [b]
      refine ⟨y', mem_of_append hy, ?_⟩
      rw [hz] at hxy
      refine (append_inj hxy ?_).1
      have h1 := congrArg length hxy
      have h2 := congrArg length hz
      simp [packPath_length] at h1 h2 ⊢
      lia

theorem pack_ordered (T : tree ℕ) : Ordered (pack T) := by
  classical
  rintro ⟨x, hx⟩ a b hba ⟨y, hy, hxy⟩
  induction y using reverseRecOn with
  | nil => simp [packPath] at hxy
  | append_singleton y n _ =>
    rw [packPath_concat] at hxy
    obtain ⟨rfl, h2⟩ := append_inj' hxy rfl
    obtain rfl := singleton_inj.mp h2
    let p := fun k => y ++ [k] ∈ T
    have hcount : ∀ m, {k | k < m ∧ y ++ [k] ∈ T}.ncard = Nat.count p m := by
      intro m
      rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
      congr
      ext k
      simp [p]
    rcases hba.lt_or_eq with hlt | rfl
    · rw [hcount] at hlt
      have hcard : ∀ hf : (Set.ofPred p).Finite, b < hf.toFinset.card :=
        fun hf => hlt.trans_le (Nat.count_le_card hf n)
      exact ⟨y ++ [Nat.nth p b], Nat.nth_mem b hcard, by
        rw [packPath_concat, hcount, Nat.count_nth hcard]⟩
    · exact ⟨y ++ [n], hy, by rw [packPath_concat]⟩

/-- The maximal ordered subtree of `T` is unchanged by packing, so it lies in `pack T`. -/
theorem maxOrdered_le_pack (T : tree ℕ) : maxOrdered T ≤ pack T :=
  fun x hx ↦
    ⟨x, maxOrdered_le T hx, packPath_eq_self_of_ordered (maxOrdered_le T) (maxOrdered_ordered T) hx⟩

theorem packPath_leaves (T : tree ℕ) {x : List ℕ} (h : x ∈ leaves T) :
    packPath T x ∈ leaves (pack T) := by
  refine ⟨⟨x, h.1, rfl⟩, Set.eq_empty_iff_forall_notMem.2 fun k hk => ?_⟩
  obtain ⟨z, hz, hzk⟩ := hk
  rcases eq_nil_or_concat' z with rfl | ⟨w, j, rfl⟩
  · simp [packPath] at hzk
  rw [packPath_concat] at hzk
  have hw := packPath_injOn T (mem_of_append hz) h.1 (append_inj' hzk rfl).1
  subst hw
  have hj : j ∈ kidsAt T w := hz
  rw [h.2] at hj
  exact hj

end Descriptive.Tree
