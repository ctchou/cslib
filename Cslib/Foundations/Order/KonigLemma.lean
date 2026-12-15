/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Init
public import Mathlib.Order.KonigLemma

/-! # Extensions to Mathlib's König's lemma API -/

public section

/-- A variant of `exists_seq_forall_proj_of_forall_finite` in which only the projections
between consecutive types are given: if `α 0` is finite, each `α i` is nonempty, and every fiber
of each `π i : α (i + 1) → α i` is finite, then there is a sequence `f` with `f i ∈ α i`
such that `π i (f (i + 1)) = f i` for all `i`. -/
theorem exists_seq_forall_proj_succ_of_forall_finite {α : ℕ → Type*} [Finite (α 0)]
    [∀ i, Nonempty (α i)] (π : (i : ℕ) → α (i + 1) → α i)
    (hfin : ∀ i a, {b : α (i + 1) | π i b = a}.Finite) :
    ∃ f : (i : ℕ) → α i, ∀ i, π i (f (i + 1)) = f i := by
  -- The iterated projection from `α j` to `α i` for `i ≤ j`.
  let π' : {i j : ℕ} → i ≤ j → α j → α i := fun {i} _ hij ↦
    Nat.leRec (motive := fun j _ ↦ α j → α i) id (fun k _ g ↦ g ∘ π k) hij
  have π'_refl : ∀ ⦃i⦄ (a : α i), π' le_rfl a = a := fun _ _ ↦ by simp [π']
  have π'_succ : ∀ {i k} (hik : i ≤ k) (a : α (k + 1)),
      π' (hik.trans k.le_succ) a = π' hik (π k a) := fun hik _ ↦ by
    simp only [π']
    rw [Nat.leRec_succ _ _ hik]
    rfl
  have π'_trans : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k) a,
      π' hij (π' hjk a) = π' (hij.trans hjk) a := by
    intro i j k hij hjk a
    induction k, hjk using Nat.le_induction with
    | base => rw [π'_refl]
    | succ k hjk ih => rw [π'_succ hjk, ih, ← π'_succ (hij.trans hjk)]
  have π'_one : ∀ i (b : α (i + 1)), π' (Nat.le_add_right i 1) b = π i b := fun i b ↦ by
    have := π'_succ (le_refl i) b
    rwa [π'_refl] at this
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite π' π'_refl π'_trans
    fun i a ↦ by simpa only [π'_one] using hfin i a
  exact ⟨f, fun i ↦ (π'_one i _).symm.trans (hf _)⟩
