/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.DA.Reachable
public import Cslib.Computability.Automata.NA.SafraConstruction.Completeness
public import Cslib.Computability.Automata.NA.SafraConstruction.Implementation
public import Cslib.Computability.Automata.NA.SafraConstruction.Soundness

/-! # Correctness of the Safra construction

This is the capstone file that brings everything together.
-/

@[expose] public section

namespace Cslib.Automata.NA.Buchi

open Descriptive List Set Automata ωAcceptor SafraConstruction

variable {State : Type} {Symbol : Type*}

/-- The Safra construction does not change the ω-language being accepted. -/
theorem macroDA_language_eq [Finite State] (na : NA.Buchi State Symbol) :
    language na.toMacroDA = language na := by
  have hs := na.safraSpec_macroDA
  ext as
  exact ⟨hs.safraSpec_sound, hs.safraSpec_complete⟩

/-- If the Büchi automaton has only finitely many states, then the Rabin automaton
has only finitely many reachable states. -/
theorem macroDA_reachable_finite [Finite State] (na : NA.Buchi State Symbol) :
    na.toMacroDA.reachable.Finite := by
  have hs := na.safraSpec_macroDA
  refine MacroState.wellFormed_macroState_finite.subset ?_
  rintro _ ⟨as, rfl⟩
  exact hs.macro_mtr_wellFormed _ as hs.start_wellFormed

/-- The Safra construction followed by a restrction to reachable states does not change
the ω-language being accepted. -/
theorem macroDA_reachable_language_eq [Finite State] (na : NA.Buchi State Symbol) :
    language na.toMacroDA.toReachableDA = language na := by
  rw [DA.Rabin.toReachableDA_language_eq, na.macroDA_language_eq]

end Cslib.Automata.NA.Buchi
