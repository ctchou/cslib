/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

--public import Cslib.Foundations.Relation.Basic
--public import Cslib.Foundations.Semantics.LTS.OmegaExecution

public import Mathlib.Order.Atoms.Finite
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Set.Finite.Lattice

/-! # Tests about Konig's lemma
-/

@[expose] public section

namespace Relation

variable {α β : Type*}

abbrev successors (r : α → β → Prop) (a : α) : Set β := {b | r a b}

def reachableFrom (r : α → α → Prop) (a : α) : Set α :=
  {b | ReflTransGen r a b}

theorem konig_lemma (r : α → α → Prop) (hfin : ∀ a, (successors r a).Finite)
    (a0 : α) (hinf : (reachableFrom r a0).Infinite) :
    ∃ as : ℕ → α, as 0 = a0 ∧ ∀ k, r (as k) (as (k + 1)) := by
  have step (a : {a // (reachableFrom r a).Infinite}) :
      ∃ b, r a b ∧ (reachableFrom r b).Infinite := by
    by_contra! hb
    refine a.property (((Set.finite_singleton a.val).union
      ((hfin a).biUnion fun b hab ↦ hb b hab)).subset fun c hc ↦ ?_)
    rcases hc.cases_head with rfl | ⟨b, hab, hbc⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion hab hbc)
  let as (n : ℕ) : {a // (reachableFrom r a).Infinite} :=
    Nat.rec ⟨a0, hinf⟩ (fun _ a ↦ ⟨(step a).choose, (step a).choose_spec.right⟩) n
  exact ⟨fun n ↦ (as n).val, rfl, fun n ↦ (step (as n)).choose_spec.left⟩

end Relation

section MathlibKonig

variable {α : Type*}

theorem exists_seq_covby_of_forall_covby_finite' [PartialOrder α] [IsStronglyAtomic α]
    {b : α} (hfin : ∀ (a : α), {x : α | a ⋖ x}.Finite) (hb : (Set.Ici b).Infinite) :
    ∃ (f : ℕ → α), f 0 = b ∧ ∀ (i : ℕ), f i ⋖ f (i + 1) := by
  have hinf : (Relation.reachableFrom (· ⋖ ·) b).Infinite := by
    intro hR
    obtain ⟨a, ha, hmax⟩ := (hR.inter_of_left {a | (Set.Ici a).Infinite}).exists_maximal
      ⟨b, .refl, hb⟩
    obtain ⟨c, hac, hc⟩ := exists_covby_infinite_Ici_of_infinite_Ici ha.right (hfin a)
    exact hac.lt.not_ge (hmax ⟨ha.left.tail hac, hc⟩ hac.le)
  exact Relation.konig_lemma (· ⋖ ·) hfin b hinf

end MathlibKonig

-- namespace Cslib.LTS

-- variable {State Symbol : Type*}

-- def reachableFrom (lts : LTS State Symbol) (s : State) : Set State :=
--   {s' | lts.CanReach s s'}

-- /-- König's lemma: if infinitely many states are reachable from `init` in an image-finite LTS
-- with finitely many labels, then there is an infinite execution starting from `init`. -/
-- theorem konig_weak [Finite Symbol] (lts : LTS State Symbol) [lts.ImageFinite]
--     (init : State) (hinfinite : (lts.reachableFrom init).Infinite) :
--     ∃ (states : ωSequence State) (labels : ωSequence Symbol),
--       lts.OmegaExecution states labels ∧ states 0 = init := by
--   let r (s t : State) := ∃ μ, lts.Tr s μ t
--   have hfin (s : State) : (Relation.successors r s).Finite := by
--     refine (Set.finite_iUnion fun μ ↦ Set.toFinite (lts.image s μ)).subset fun t ht ↦ ?_
--     obtain ⟨μ, htr⟩ := ht
--     exact Set.mem_iUnion.mpr ⟨μ, htr⟩
--   have hreach {s t : State} {μs : List Symbol} (h : lts.MTr s μs t) :
--       Relation.ReflTransGen r s t := by
--     induction h with
--     | refl => exact .refl
--     | stepL htr _ ih => exact .head ⟨_, htr⟩ ih
--   have hsub : lts.reachableFrom init ⊆ Relation.reachableFrom r init := by
--     rintro t ⟨μs, hmtr⟩
--     exact hreach hmtr
--   obtain ⟨ss, h0, hss⟩ := Relation.konig_lemma r hfin init (hinfinite.mono hsub)
--   exact ⟨⟨ss⟩, ⟨fun n ↦ (hss n).choose⟩, fun n ↦ (hss n).choose_spec, h0⟩

-- end Cslib.LTS
