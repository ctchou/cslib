/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Foundations.Relation.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

import Mathlib.Data.Set.Finite.Lattice

/-! # Tests about Konig's lemma
-/

@[expose] public section

namespace Relation

open Cslib

variable {α : Type*}

def reachableFrom (r : α → α → Prop) (a : α) : Set α :=
  {b | ReflTransGen r a b}

theorem weak_konig (r : α → α → Prop) (hfin : ∀ a, (successors r a).Finite)
    (a0 : α) (hinf : (reachableFrom r a0).Infinite) :
    ∃ as : ωSequence α, as 0 = a0 ∧ ∀ k, r (as k) (as (k + 1)) := by
  -- an element reaching infinitely many elements has a successor that does too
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
  exact ⟨⟨fun n ↦ (as n).val⟩, rfl, fun n ↦ (step (as n)).choose_spec.left⟩

end Relation

namespace Cslib.LTS

variable {State Symbol : Type*}

def reachableFrom (lts : LTS State Symbol) (s : State) : Set State :=
  {s' | lts.CanReach s s'}

/-- König's lemma: if infinitely many states are reachable from `init` in an image-finite LTS
with finitely many labels, then there is an infinite execution starting from `init`. -/
theorem konig_weak [Finite Symbol] (lts : LTS State Symbol) [lts.ImageFinite]
    (init : State) (hinfinite : (lts.reachableFrom init).Infinite) :
    ∃ (states : ωSequence State) (labels : ωSequence Symbol),
      lts.OmegaExecution states labels ∧ states 0 = init := by
  let r (s t : State) := ∃ μ, lts.Tr s μ t
  have hfin (s : State) : (Relation.successors r s).Finite := by
    refine (Set.finite_iUnion fun μ ↦ Set.toFinite (lts.image s μ)).subset fun t ht ↦ ?_
    obtain ⟨μ, htr⟩ := ht
    exact Set.mem_iUnion.mpr ⟨μ, htr⟩
  have hreach {s t : State} {μs : List Symbol} (h : lts.MTr s μs t) :
      Relation.ReflTransGen r s t := by
    induction h with
    | refl => exact .refl
    | stepL htr _ ih => exact .head ⟨_, htr⟩ ih
  have hsub : lts.reachableFrom init ⊆ Relation.reachableFrom r init := by
    rintro t ⟨μs, hmtr⟩
    exact hreach hmtr
  obtain ⟨ss, h0, hss⟩ := Relation.weak_konig r hfin init (hinfinite.mono hsub)
  exact ⟨ss, ⟨fun n ↦ (hss n).choose⟩, fun n ↦ (hss n).choose_spec, h0⟩

end Cslib.LTS
