/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.DA.Basic

/-! # Restricting a deterministic automaton to its reachable states
-/

@[expose] public section

namespace Cslib.Automata.DA

open ωAcceptor

variable {State : Type} {Symbol : Type*}

def reachable (da : DA State Symbol) : Set State :=
  { s | ∃ as, da.mtr da.start as = s }

theorem run_reachable (da : DA State Symbol) (as : ωSequence Symbol) (n : ℕ) :
    da.run as n ∈ da.reachable :=
  ⟨as.extract 0 n, mtr_extract_eq_run⟩

def toReachableDA (da : DA State Symbol) : DA (da.reachable) Symbol where
  start := ⟨da.start, [], rfl⟩
  tr s a := ⟨da.tr s.val a, by
    obtain ⟨as, h⟩ := s.property
    use as ++ [a]
    rw [FLTS.mtr_concat_eq, h]⟩

theorem toReachableDA_run (da : DA State Symbol) (as : ωSequence Symbol) (n : ℕ) :
    (da.toReachableDA.run as n).val = da.run as n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, ← ih]
    rfl

namespace Rabin

def toReachableDA (da : DA.Rabin State Symbol) : DA.Rabin (da.reachable) Symbol where
  toDA := da.toDA.toReachableDA
  pairs := { p | ∃ acc rej, ⟨acc, rej⟩ ∈ da.pairs ∧ p = ⟨{s | s.val ∈ acc}, {s | s.val ∈ rej}⟩ }

theorem toReachableDA_language_eq (da : DA.Rabin State Symbol) :
    language da.toReachableDA = language da := by
  have hrun := DA.toReachableDA_run da.toDA
  ext xs
  constructor
  · rintro ⟨_, ⟨acc, rej, hp, rfl⟩, h1, h2⟩
    refine ⟨⟨acc, rej⟩, hp, h1.mono fun k hk => ?_, h2.mono fun k hk => ?_⟩
    · rw [← hrun]; exact hk
    · rw [← hrun]; exact hk
  · rintro ⟨⟨acc, rej⟩, hp, h1, h2⟩
    refine ⟨_, ⟨acc, rej, hp, rfl⟩, h1.mono fun k hk => ?_, h2.mono fun k hk => ?_⟩
    · change (da.toDA.toReachableDA.run xs k).val ∈ acc
      rw [hrun]; exact hk
    · change (da.toDA.toReachableDA.run xs k).val ∉ rej
      rw [hrun]; exact hk

end Rabin

end Cslib.Automata.DA
