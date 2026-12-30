/-
Copyright (c) 2027 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.Basic

/-! # Restricting a nondeterministic automaton to its reachable states

This file defines a construction on `Automata.NA` that restricts its state type to
the subtype of its reachable states and proves that this construction preserves the
language of finite words accepted by the automaton.  Similar results for acceptance
conditions on infinite words are possible, but are left to future work.
-/

@[expose] public section

namespace Cslib.Automata.NA

open ωAcceptor

variable {State : Type} {Symbol : Type*}

/-- The set of reachable states of a nondeterministic automaton. -/
def reachable (na : NA State Symbol) : Set State :=
  { s | ∃ s0, s0 ∈ na.start ∧ na.CanReach s0 s }

/-- `na.AllReachable` means that all states of `na` are reachable. -/
abbrev AllReachable (na : NA State Symbol) : Prop :=
  na.reachable = Set.univ

theorem reachable_of_mtr {na : NA State Symbol} {s : State} (hs : s ∈ na.reachable)
    {xs : List Symbol} {s' : State} (ht : na.MTr s xs s') : s' ∈ na.reachable :=
  let ⟨s0, hs0, xs0, hm⟩ := hs
  ⟨s0, hs0, xs0 ++ xs, hm.comp _ ht⟩

/-- Restricting the state space of a nondeterministic automaton to the subtype of
its reachable states. -/
def toReachableNA (na : NA State Symbol) : NA na.reachable Symbol where
  start := { s | s.val ∈ na.start }
  Tr s x s' := na.Tr s.val x s'.val

theorem mtr_of_toReachableNA_mtr {na : NA State Symbol} {s s' : na.reachable} {xs : List Symbol}
    (h : na.toReachableNA.MTr s xs s') : na.MTr s.val xs s'.val := by
  induction h with
  | refl => exact .refl
  | stepL htr _ ih => exact .stepL htr ih

theorem toReachableNA_mtr_of_mtr {na : NA State Symbol} {s s' : State} {xs : List Symbol}
    (hr : s ∈ na.reachable) (ht : na.MTr s xs s') :
    na.toReachableNA.MTr ⟨s, hr⟩ xs ⟨s', reachable_of_mtr hr ht⟩ := by
  induction ht with
  | refl => exact .refl
  | stepL htr _ ih => exact .stepL (by exact htr) (ih (reachable_of_mtr hr (.single _ htr)))

theorem toReachableNA_allReachable (na : NA State Symbol) : na.toReachableNA.AllReachable := by
  refine Set.eq_univ_of_forall fun ⟨s, s0, hs0, xs, hm⟩ ↦ ?_
  have hr : s0 ∈ na.reachable := ⟨s0, hs0, .refl _ s0⟩
  exact ⟨⟨s0, hr⟩, hs0, xs, toReachableNA_mtr_of_mtr hr hm⟩

namespace FinAcc

open Acceptor

/-- Restricting the state space of a nondeterministic `FinAcc` automaton to the subtype of
its reachable states. -/
def toReachableNA (na : NA.FinAcc State Symbol) : NA.FinAcc (na.reachable) Symbol where
  toNA := na.toNA.toReachableNA
  accept := { s | s.val ∈ na.accept }

/-- Restricting to the subtype of reachable states does not change the language
accepted by a nondeterministic `FinAcc` automaton. -/
theorem toReachableNA_language_eq (na : NA.FinAcc State Symbol) :
    language na.toReachableNA = language na := by
  ext xs
  constructor
  · rintro ⟨s, hs, s', hs', hm⟩
    exact ⟨s.val, hs, s'.val, hs', mtr_of_toReachableNA_mtr hm⟩
  · rintro ⟨s, hs, s', hs', hm⟩
    have hr : s ∈ na.reachable := ⟨s, hs, .refl _ s⟩
    exact ⟨⟨s, hr⟩, hs, ⟨s', reachable_of_mtr hr hm⟩, hs', toReachableNA_mtr_of_mtr hr hm⟩

end FinAcc

end Cslib.Automata.NA
