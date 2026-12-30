/-
Copyright (c) 2027 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.Simulation
public import Cslib.Foundations.Semantics.LTS.Bisimulation

/-! # Bisimulation between nondeterministic automata
-/

@[expose] public section

namespace Cslib.Automata.NA.FinAcc

open Acceptor
open scoped LTS

variable {Symbol State State1 State2 State3 : Type*} {na : NA.FinAcc State Symbol}
  {na1 : NA.FinAcc State1 Symbol} {na2 : NA.FinAcc State2 Symbol} {na3 : NA.FinAcc State3 Symbol}

section Bisimulation

/-! ## Bisimulation -/

structure IsBisimulation (na1 : NA.FinAcc State1 Symbol) (na2 : NA.FinAcc State2 Symbol)
    (r : State1 → State2 → Prop) : Prop where
  isSimulation : na1.IsSimulation na2 r
  flip_isSimulation : na2.IsSimulation na1 (flip r)

abbrev IsHomBisimulation (na : NA.FinAcc State Symbol) := IsBisimulation na na

theorem IsBisimulation.lts_isBisimulation {r : State1 → State2 → Prop}
    (h : IsBisimulation na1 na2 r) : na1.toLTS.IsBisimulation na2.toLTS r :=
  LTS.IsBisimulation.isSimulation_iff.mpr ⟨h.isSimulation.lts, h.flip_isSimulation.lts⟩

theorem IsBisimulation.isSimulation_iff {r : State1 → State2 → Prop} :
    IsBisimulation na1 na2 r ↔ IsSimulation na1 na2 r ∧ IsSimulation na2 na1 (flip r) :=
  ⟨fun h ↦ ⟨h.isSimulation, h.flip_isSimulation⟩, fun h ↦ ⟨h.left, h.right⟩⟩

theorem IsHomBisimulation.eq (na : NA.FinAcc State Symbol) : na.IsHomBisimulation Eq where
  isSimulation := IsHomSimulation.eq na
  flip_isSimulation := by
    rw [show flip (Eq (α := State)) = Eq by ext; exact eq_comm]
    exact IsHomSimulation.eq na

theorem IsBisimulation.inv {r : State1 → State2 → Prop}
    (h : IsBisimulation na1 na2 r) : IsBisimulation na2 na1 (flip r) where
  isSimulation := h.flip_isSimulation
  flip_isSimulation := h.isSimulation

theorem IsBisimulation.comp {r : State1 → State2 → Prop} {r' : State2 → State3 → Prop}
    (h : IsBisimulation na1 na2 r) (h' : IsBisimulation na2 na3 r') :
    IsBisimulation na1 na3 (Relation.Comp r r') where
  isSimulation := h.isSimulation.comp h'.isSimulation
  flip_isSimulation := by
    rw [Relation.flip_comp]
    exact h'.flip_isSimulation.comp h.flip_isSimulation

theorem IsBisimulation.sup {r r' : State1 → State2 → Prop}
    (h : IsBisimulation na1 na2 r) (h' : IsBisimulation na1 na2 r') :
    IsBisimulation na1 na2 (r ⊔ r') where
  isSimulation := h.isSimulation.sup h'.isSimulation
  flip_isSimulation := h.flip_isSimulation.sup h'.flip_isSimulation

theorem IsBisimulation.accepts_iff {r : State1 → State2 → Prop} {xs : List Symbol}
    (h : IsBisimulation na1 na2 r) : Accepts na1 xs ↔ Accepts na2 xs :=
  ⟨h.isSimulation.accepts, h.flip_isSimulation.accepts⟩

theorem IsBisimulation.language_eq {r : State1 → State2 → Prop}
    (h : IsBisimulation na1 na2 r) : language na1 = language na2 :=
  le_antisymm h.isSimulation.language_le h.flip_isSimulation.language_le

end Bisimulation

section Bisimilarity

/-! ## Bisimilarity -/

def Bisimilarity (na1 : NA.FinAcc State1 Symbol) (na2 : NA.FinAcc State2 Symbol)
    (s1 : State1) (s2 : State2) : Prop :=
  ∃ r, r s1 s2 ∧ IsBisimulation na1 na2 r

scoped notation s1:max " ~[" na1 "," na2 "] " s2:max => Bisimilarity na1 na2 s1 s2

abbrev HomBisimilarity (na : NA.FinAcc State Symbol) := Bisimilarity na na

scoped notation s:max " ~[" na "] " s':max => HomBisimilarity na s s'

theorem HomBisimilarity.refl (na : NA.FinAcc State Symbol) (s : State) : s ~[na] s :=
  ⟨Eq, rfl, IsHomBisimulation.eq na⟩

theorem Bisimilarity.symm {s1 : State1} {s2 : State2} (h : s1 ~[na1,na2] s2) :
    s2 ~[na2,na1] s1 :=
  let ⟨r, hr, hb⟩ := h
  ⟨flip r, hr, hb.inv⟩

theorem Bisimilarity.trans {s1 : State1} {s2 : State2} {s3 : State3}
    (h : s1 ~[na1,na2] s2) (h' : s2 ~[na2,na3] s3) : s1 ~[na1,na3] s3 :=
  let ⟨r, hr, hb⟩ := h
  let ⟨r', hr', hb'⟩ := h'
  ⟨Relation.Comp r r', ⟨s2, hr, hr'⟩, hb.comp hb'⟩

/-- `calc` support for bisimilarity. -/
instance : Trans (Bisimilarity na1 na2) (Bisimilarity na2 na3) (Bisimilarity na1 na3) where
  trans := Bisimilarity.trans

/-- If there is any bisimulation between `na1` and `na2`, then bisimilarity is a simulation. -/
theorem Bisimilarity.isSimulation {r : State1 → State2 → Prop} (h : IsBisimulation na1 na2 r) :
    IsSimulation na1 na2 (Bisimilarity na1 na2) where
  lts := by
    rintro s1 s2 ⟨r', hr, hb⟩ μ s1' htr
    obtain ⟨s2', htr', hr'⟩ := hb.isSimulation.lts.follow hr htr
    exact ⟨s2', htr', r', hr', hb⟩
  start _ hs1 :=
    let ⟨s2, hs2, hr⟩ := h.isSimulation.start hs1
    ⟨s2, hs2, r, hr, h⟩
  accept := fun _ _ ⟨_, hr, hb⟩ hs1 ↦ hb.isSimulation.accept hr hs1

/-- If there is any bisimulation between `na1` and `na2`, then bisimilarity is a bisimulation.
The hypothesis is needed because unlike in the case of `LTS`, there may not be any bisimulation
between two different `NA.FinAcc`s due to the condition `start` of `IsSimulation`. -/
theorem Bisimilarity.isBisimulation {r : State1 → State2 → Prop} (h : IsBisimulation na1 na2 r) :
    IsBisimulation na1 na2 (Bisimilarity na1 na2) where
  isSimulation := Bisimilarity.isSimulation h
  flip_isSimulation := by
    rw [show flip (Bisimilarity na1 na2) = Bisimilarity na2 na1 by
      ext; exact ⟨Bisimilarity.symm, Bisimilarity.symm⟩]
    exact Bisimilarity.isSimulation h.inv

/-- `HomBisimilarity` is always nonempty bedause it contains the identity relation. -/
theorem HomBisimilarity.isHomBisimulation : IsHomBisimulation na (HomBisimilarity na) :=
  Bisimilarity.isBisimulation (IsHomBisimulation.eq na)

/-- Bisimilarity contains every bisimulation. -/
theorem IsBisimulation.le_bisimilarity {r : State1 → State2 → Prop}
    (h : IsBisimulation na1 na2 r) : r ≤ Bisimilarity na1 na2 :=
  fun _ _ hr ↦ ⟨r, hr, h⟩

/-- The union of bisimilarity with any bisimulation is bisimilarity. -/
theorem Bisimilarity.gfp {r : State1 → State2 → Prop} (h : IsBisimulation na1 na2 r) :
    Bisimilarity na1 na2 ⊔ r = Bisimilarity na1 na2 :=
  sup_eq_left.mpr h.le_bisimilarity

theorem HomBisimilarity.eqv (na : NA.FinAcc State Symbol) : Equivalence (· ~[na] ·) where
  refl := HomBisimilarity.refl na
  symm := Bisimilarity.symm
  trans := Bisimilarity.trans

instance : IsEquiv State (· ~[na] ·) where
  refl := HomBisimilarity.refl na
  symm _ _ := Bisimilarity.symm
  trans _ _ _ := Bisimilarity.trans

end Bisimilarity

section Order

/-! ## Order properties -/

instance : Max {r // IsBisimulation na1 na2 r} where
  max r s := ⟨r.val ⊔ s.val, IsBisimulation.sup r.property s.property⟩

@[simp] lemma IsBisimulation.coe_sup (r s : {r // IsBisimulation na1 na2 r}) :
    (↑(r ⊔ s) : State1 → State2 → Prop) = (r : State1 → State2 → Prop) ⊔ s := rfl

/-- Bisimulations equipped with union form a join-semilattice. -/
instance : SemilatticeSup {r // IsBisimulation na1 na2 r} where
  sup r s := r ⊔ s
  le_sup_left r s := by simp [← Subtype.coe_le_coe]
  le_sup_right r s := by simp [← Subtype.coe_le_coe]
  sup_le r s t := by simp [← Subtype.coe_le_coe]; tauto

/-- If there is any bisimulation, then bisimilarity is the top element in the inclusion order on
bisimulations. There is no bottom element in general, because bisimulations must relate the start
states. -/
instance [Nonempty {r // IsBisimulation na1 na2 r}] :
    OrderTop {r // IsBisimulation na1 na2 r} where
  top := ⟨Bisimilarity na1 na2,
    let ⟨r⟩ := ‹Nonempty {r // IsBisimulation na1 na2 r}›
    Bisimilarity.isBisimulation r.property⟩
  le_top r := r.property.le_bisimilarity

/-- There is always a bisimulation between an automaton and itself, namely equality. -/
instance : Nonempty {r // IsHomBisimulation na r} :=
  ⟨Eq, IsHomBisimulation.eq na⟩

end Order

end Cslib.Automata.NA.FinAcc
