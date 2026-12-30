/-
Copyright (c) 2027 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Semantics.LTS.Simulation

/-! # Simulation between nondeterministic automata
-/

@[expose] public section

namespace Cslib.Automata.NA.FinAcc

open Acceptor
open scoped LTS

variable {Symbol State State1 State2 State3 : Type*} {na : NA.FinAcc State Symbol}
  {na1 : NA.FinAcc State1 Symbol} {na2 : NA.FinAcc State2 Symbol} {na3 : NA.FinAcc State3 Symbol}

section Simulation

/-! ## Simulation -/

structure IsSimulation (na1 : NA.FinAcc State1 Symbol) (na2 : NA.FinAcc State2 Symbol)
    (r : State1 → State2 → Prop) : Prop where
  lts : na1.toLTS.IsSimulation na2.toLTS r
  start : ∀ ⦃s1⦄, s1 ∈ na1.start → ∃ s2, s2 ∈ na2.start ∧ r s1 s2
  accept : ∀ ⦃s1 s2⦄, r s1 s2 → s1 ∈ na1.accept → s2 ∈ na2.accept

abbrev IsHomSimulation (na : NA.FinAcc State Symbol) := IsSimulation na na

theorem IsHomSimulation.eq (na : NA.FinAcc State Symbol) : na.IsHomSimulation Eq where
  lts := by grind [LTS.IsSimulation]
  start s hs := ⟨s, hs, rfl⟩
  accept := by rintro s _ rfl hs; exact hs

theorem IsSimulation.comp {r : State1 → State2 → Prop} {r' : State2 → State3 → Prop}
    (h : IsSimulation na1 na2 r) (h' : IsSimulation na2 na3 r') :
    IsSimulation na1 na3 (Relation.Comp r r') where
  lts := h.lts.comp _ _ h'.lts
  start _ hs1 :=
    let ⟨_, hs2, hr⟩ := h.start hs1
    let ⟨s3, hs3, hr'⟩ := h'.start hs2
    ⟨s3, hs3, _, hr, hr'⟩
  accept := fun _ _ ⟨_, hr, hr'⟩ hs1 ↦ h'.accept hr' (h.accept hr hs1)

theorem IsSimulation.sup {r r' : State1 → State2 → Prop}
    (h : IsSimulation na1 na2 r) (h' : IsSimulation na1 na2 r') :
    IsSimulation na1 na2 (r ⊔ r') where
  lts := h.lts.sup h'.lts
  start _ hs1 :=
    let ⟨s2, hs2, hr⟩ := h.start hs1
    ⟨s2, hs2, Or.inl hr⟩
  accept _ _ hr := hr.elim (h.accept ·) (h'.accept ·)

theorem IsSimulation.accepts {r : State1 → State2 → Prop} {xs : List Symbol}
    (hs : IsSimulation na1 na2 r) (ha : Accepts na1 xs) : Accepts na2 xs := by
  obtain ⟨s1, hs1, s1', hs1', htr⟩ := ha
  obtain ⟨s2, hs2, hr⟩ := hs.start hs1
  obtain ⟨s2', htr', hr'⟩ := hs.lts.sim_trace hr xs s1' htr
  exact ⟨s2, hs2, s2', hs.accept hr' hs1', htr'⟩

theorem IsSimulation.language_le {r : State1 → State2 → Prop}
    (hs : IsSimulation na1 na2 r) : language na1 ≤ language na2 :=
  fun _ ha ↦ hs.accepts ha

end Simulation

section Similarity

/-! ## Similarity -/

def Similarity (na1 : NA.FinAcc State1 Symbol) (na2 : NA.FinAcc State2 Symbol)
    (s1 : State1) (s2 : State2) : Prop :=
  ∃ r, r s1 s2 ∧ IsSimulation na1 na2 r

scoped notation s1:max " ≤[" na1 "," na2 "] " s2:max => Similarity na1 na2 s1 s2

abbrev HomSimilarity (na : NA.FinAcc State Symbol) := Similarity na na

scoped notation s:max " ≤[" na "] " s':max => HomSimilarity na s s'

theorem HomSimilarity.refl (na : NA.FinAcc State Symbol) (s : State) : s ≤[na] s :=
  ⟨Eq, rfl, IsHomSimulation.eq na⟩

theorem Similarity.trans {s1 : State1} {s2 : State2} {s3 : State3}
    (h : s1 ≤[na1,na2] s2) (h' : s2 ≤[na2,na3] s3) : s1 ≤[na1,na3] s3 :=
  let ⟨r, hr, hb⟩ := h
  let ⟨r', hr', hb'⟩ := h'
  ⟨Relation.Comp r r', ⟨s2, hr, hr'⟩, hb.comp hb'⟩

/-- `calc` support for Similarity. -/
instance : Trans (Similarity na1 na2) (Similarity na2 na3) (Similarity na1 na3) where
  trans := Similarity.trans

/-- If there is any simulation between `na1` and `na2`, then similarity is a simulation.
The hypothesis is needed because unlike in the case of `LTS`, there may not be any simulation
between two different `NA.FinAcc`s due to the condition `start`. -/
theorem Similarity.isSimulation {r : State1 → State2 → Prop} (h : IsSimulation na1 na2 r) :
    IsSimulation na1 na2 (Similarity na1 na2) where
  lts := by
    rintro s1 s2 ⟨r', hr, hb⟩ μ s1' htr
    obtain ⟨s2', htr', hr'⟩ := hb.lts.follow hr htr
    exact ⟨s2', htr', r', hr', hb⟩
  start _ hs1 :=
    let ⟨s2, hs2, hr⟩ := h.start hs1
    ⟨s2, hs2, r, hr, h⟩
  accept := fun _ _ ⟨_, hr, hb⟩ hs1 ↦ hb.accept hr hs1

/-- `HomSimilarity` is always nonempty bedause it contains the identity relation. -/
theorem HomSimilarity.isHomSimulation : IsHomSimulation na (HomSimilarity na) :=
  Similarity.isSimulation (IsHomSimulation.eq na)

/-- Similarity contains every Simulation. -/
theorem IsSimulation.le_similarity {r : State1 → State2 → Prop}
    (h : IsSimulation na1 na2 r) : r ≤ Similarity na1 na2 :=
  fun _ _ hr ↦ ⟨r, hr, h⟩

/-- The union of Similarity with any Simulation is Similarity. -/
theorem Similarity.gfp {r : State1 → State2 → Prop} (h : IsSimulation na1 na2 r) :
    Similarity na1 na2 ⊔ r = Similarity na1 na2 :=
  sup_eq_left.mpr h.le_similarity

instance : IsPreorder State (· ≤[na] ·) where
  refl := HomSimilarity.refl na
  trans _ _ _ := Similarity.trans

end Similarity

section Order

/-! ## Order properties -/

instance : Max {r // IsSimulation na1 na2 r} where
  max r s := ⟨r.val ⊔ s.val, IsSimulation.sup r.property s.property⟩

@[simp] lemma IsSimulation.coe_sup (r s : {r // IsSimulation na1 na2 r}) :
    (↑(r ⊔ s) : State1 → State2 → Prop) = (r : State1 → State2 → Prop) ⊔ s := rfl

/-- Simulations equipped with union form a join-semilattice. -/
instance : SemilatticeSup {r // IsSimulation na1 na2 r} where
  sup r s := r ⊔ s
  le_sup_left r s := by simp [← Subtype.coe_le_coe]
  le_sup_right r s := by simp [← Subtype.coe_le_coe]
  sup_le r s t := by simp [← Subtype.coe_le_coe]; tauto

/-- If there is any Simulation, then Similarity is the top element in the inclusion order on
Simulations. There is no bottom element in general, because Simulations must relate the start
states. -/
instance [Nonempty {r // IsSimulation na1 na2 r}] :
    OrderTop {r // IsSimulation na1 na2 r} where
  top := ⟨Similarity na1 na2,
    let ⟨r⟩ := ‹Nonempty {r // IsSimulation na1 na2 r}›
    Similarity.isSimulation r.property⟩
  le_top r := r.property.le_similarity

/-- There is always a Simulation between an automaton and itself, namely equality. -/
instance : Nonempty {r // IsHomSimulation na r} :=
  ⟨Eq, IsHomSimulation.eq na⟩

end Order

end Cslib.Automata.NA.FinAcc
