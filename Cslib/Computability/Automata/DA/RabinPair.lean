/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Semantics.FLTS.FLTSToLTS

/-! # Translation of Deterministic Automata into Nonodeterministic Automata.

This is the general version of the standard translation of DFAs into NFAs. -/

@[expose] public section

namespace Cslib.Automata.DA

open Filter ωAcceptor

variable {State Symbol : Type*}

/-- Deterministic Rabin automaton with a single pair of accepting/rejecting states. -/
structure RabinPair (State Symbol : Type*) extends DA State Symbol where
  /-- The set of pairs of accepting states and rejecting states. -/
  pair : Set State × Set State

namespace RabinPair

@[simp, scoped grind =]
instance : ωAcceptor (RabinPair State Symbol) Symbol where
  Accepts (da : RabinPair State Symbol) (xs : ωSequence Symbol) :=
    let ⟨acc, rej⟩ := da.pair
    (∃ᶠ k in atTop, da.run xs k ∈ acc) ∧
    (∀ᶠ k in atTop, da.run xs k ∉ rej)

/-- A nondeterministic Buchi automaton that accepts the words whose run in `da` visits `acc`
infinitely often and eventually avoids `rej`.  The boolean component guesses the point after
which the run avoids `rej`. -/
def toBuchiNA (da : DA.RabinPair State Symbol) : NA.Buchi (State × Bool) Symbol :=
  let ⟨acc, rej⟩ := da.pair
  { Tr s a t := t.1 = da.tr s.1 a ∧ (s.2 = true → t.2 = true) ∧ (t.2 = true → t.1 ∉ rej)
    start := {s | s.1 = da.start ∧ (s.2 = true → s.1 ∉ rej)}
    accept := {s | s.2 = true ∧ s.1 ∈ acc} }

theorem toBuchiNA_language_eq (da : DA.RabinPair State Symbol) :
    language da.toBuchiNA = language da := by
  obtain ⟨da, acc, rej⟩ := da
  apply ωLanguage.mem_ext
  intro xs
  rw [mem_language, mem_language]
  constructor
  · rintro ⟨ss, hrun, hacc⟩
    have h1 : ∀ k, (ss k).1 = da.run xs k := by
      intro k
      induction k with
      | zero => exact hrun.start.1
      | succ k ih => rw [(hrun.trans k).1, ih, DA.run_succ]
    have h2 : ∀ k, (ss k).2 = true → (ss k).1 ∉ rej := by
      intro k
      cases k with
      | zero => exact hrun.start.2
      | succ k => exact (hrun.trans k).2.2
    obtain ⟨k0, hk0⟩ := hacc.exists
    have h3 : ∀ k ≥ k0, (ss k).2 = true := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hk0.1
      | succ k _ ih => exact (hrun.trans k).2.1 ih
    refine ⟨hacc.mono fun k hk => ?_, eventually_atTop.2 ⟨k0, fun k hk => ?_⟩⟩
    · change da.run xs k ∈ acc
      rw [← h1]
      exact hk.2
    · change da.run xs k ∉ rej
      rw [← h1]
      exact h2 k (h3 k hk)
  · rintro ⟨hacc, hrej⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hrej
    refine ⟨⟨fun k => (da.run xs k, decide (N ≤ k))⟩, ⟨⟨rfl, fun h => hN 0 ?_⟩, fun k => ?_⟩, ?_⟩
    · simpa using h
    · refine ⟨DA.run_succ, fun h => ?_, fun h => hN _ ?_⟩
      · have h' : decide (N ≤ k) = true := h
        change decide (N ≤ k + 1) = true
        simp only [decide_eq_true_eq] at h' ⊢
        lia
      · simpa using h
    · refine (hacc.and_eventually (eventually_ge_atTop N)).mono fun k hk => ⟨?_, hk.1⟩
      simpa using hk.2

end RabinPair

namespace Rabin

theorem rabin_language_eq_iSup_rabinPair (da : DA.Rabin State Symbol) :
    language da = ⨆ p ∈ da.pairs, language (DA.RabinPair.mk da.toDA p) := by
  apply ωLanguage.mem_ext
  intro xs
  simp only [ωLanguage.mem_iSup, mem_language]
  constructor
  · rintro ⟨⟨acc, rej⟩, hp, h⟩
    exact ⟨(acc, rej), hp, h⟩
  · rintro ⟨⟨acc, rej⟩, hp, h⟩
    exact ⟨(acc, rej), hp, h⟩

end Rabin

end Cslib.Automata.DA
