/-
Copyright (c) 2027 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.Bisimulation
public import Cslib.Computability.Automata.NA.Reachable

/-! # Homogeneous bisimulation quotient
-/

@[expose] public section

namespace Cslib.Automata.NA.FinAcc

open Acceptor
open scoped LTS

variable {Symbol State : Type*} {na : NA.FinAcc State Symbol}

/-- The setoid on the states of `na` given by homogeneous bisimilarity. -/
def homBisimEqv (na : NA.FinAcc State Symbol) : Setoid State where
  r := HomBisimilarity na
  iseqv := HomBisimilarity.eqv na

/-- The quotient of `State` over `na.homBisimEqv`. -/
abbrev homBisimType (na : NA.FinAcc State Symbol) := Quotient na.homBisimEqv

/-- Lifting a state via the quotient map `State → na.homBisimType`. -/
abbrev homBisimLift (na : NA.FinAcc State Symbol) (s : State) : Quotient na.homBisimEqv :=
  Quotient.mk na.homBisimEqv s

/-- The set of states corresponding to an element of the quotient by `na.homBisimEqv`. -/
abbrev homBisimEqvCls (na : NA.FinAcc State Symbol) (q : Quotient na.homBisimEqv) : Set State :=
  na.homBisimLift ⁻¹' {q}

/-- The quotient of `na` by homogeneous bisimilarity. Its start states, transitions and accepting
states are the images of those of `na` under the quotient map. -/
def homBisimQuotient (na : NA.FinAcc State Symbol) :
    NA.FinAcc (Quotient na.homBisimEqv) Symbol where
  start := na.homBisimLift '' na.start
  Tr q x q' := ∃ s s', na.homBisimLift s = q ∧ na.homBisimLift s' = q' ∧ na.Tr s x s'
  accept := na.homBisimLift '' na.accept

/-- Relating each state to its equivalence class is a bisimulation between `na` and its quotient. -/
theorem homBisimQuotient_isBisimulation (na : NA.FinAcc State Symbol) :
    IsBisimulation na na.homBisimQuotient (fun s q ↦ na.homBisimLift s = q) where
  isSimulation := {
    lts := by
      rintro s _ rfl x s' htr
      exact ⟨_, ⟨s, s', rfl, rfl, htr⟩, rfl⟩
    start s hs := ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    accept := by
      rintro s _ rfl hs
      exact ⟨s, hs, rfl⟩ }
  flip_isSimulation := {
    lts := by
      rintro _ s rfl x _ ⟨t, t', ht, rfl, htr⟩
      have h : t ~[na] s := Quotient.exact ht
      obtain ⟨s', htr', hr⟩ := HomBisimilarity.isHomBisimulation.isSimulation.lts.follow h htr
      exact ⟨s', htr', (Quotient.sound (s := na.homBisimEqv) hr).symm⟩
    start := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
    accept := by
      rintro _ s rfl ⟨t, ht, hts⟩
      have h : t ~[na] s := Quotient.exact hts
      exact HomBisimilarity.isHomBisimulation.isSimulation.accept h ht }

end Cslib.Automata.NA.FinAcc
