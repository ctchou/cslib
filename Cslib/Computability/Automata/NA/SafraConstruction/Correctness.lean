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

/-! # Implementation of the Safra construction

-/

@[expose] public section

namespace Cslib.SafraConstruction

open Descriptive List Set Automata ωAcceptor

variable {State : Type} {Symbol : Type*}

theorem macroDA_language_eq [Finite State] (na : NA.Buchi State Symbol) :
    language (macroDA na) = language na := by
  have hs := safraSpec_macroDA na
  ext as
  exact ⟨safraSpec_sound hs, safraSpec_complete hs⟩

theorem macroDA_reachable_finite [Finite State] (na : NA.Buchi State Symbol) :
    (macroDA na).reachable.Finite := by
  have hs := safraSpec_macroDA na
  refine MacroState.wellFormed_macroState_finite.subset ?_
  rintro _ ⟨as, rfl⟩
  exact macro_mtr_wellFormed hs _ as hs.start_wellFormed

theorem macroDA_reachable_language_eq [Finite State] (na : NA.Buchi State Symbol) :
    language (macroDA na).toReachableDA = language na := by
  rw [DA.Rabin.toReachableDA_language_eq, macroDA_language_eq]

end Cslib.SafraConstruction
