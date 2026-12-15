/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.SafraConstruction.SafraSpec

import Cslib.Foundations.Order.KonigLemma

/-! # Soundness of the Safra construction

Assuming that a nondeterministic Büchi automaton `na` and a deterministic Rabin automaton `mda`
satisfy `SafraSpec`, we prove in this file that for any accepting run of `mda`, there exists
an accepting run of `na`.  The proof is a formalization of the "if" direction of the proof of
Proposition 1 of [Schewe2009] and requires the use of König's lemma.
-/

@[expose] public section

variable {State : Type} {Symbol : Type*}

namespace List

open Cslib Automata SafraConstruction

/-- `x.IsStableOver mda ms as` means that the path `x` is in the stable trees of all intermediate
macro-states as `mda` runs over the word `as` starting from the macro-state `ms`. -/
def IsStableOver (x : List ℕ) (mda : DA.Rabin (MacroState State) Symbol)
    (ms : MacroState State) (as : List Symbol) : Prop :=
  ∀ bs, bs <+: as → x ∈ (mda.mtr ms bs).stableTree

theorem IsStableOver.concat {x : List ℕ} {mda : DA.Rabin (MacroState State) Symbol}
    {ms : MacroState State} {as : List Symbol} {a : Symbol}
    (hst : x.IsStableOver mda ms (as ++ [a])) :
    x.IsStableOver mda ms as ∧ x ∈ (mda.tr (mda.mtr ms as) a).stableTree := by
  refine ⟨fun cs hcs ↦ hst cs (hcs.trans (prefix_append as [a])), ?_⟩
  rw [← FLTS.mtr_concat_eq]
  exact hst _ (prefix_refl _)

/-- `x.ExtendedByHost ms s` means that the path `x` is extended by the host of
the stte `s` in the macro-state `ms`. -/
structure ExtendedByHost (x : List ℕ) (ms : MacroState State) (s : State) : Prop where
  mem_states : s ∈ ms.states
  prefix_host : x <+: ms.host ⟨s, mem_states⟩

end List

namespace Cslib.SafraConstruction.SafraSpec

open Descriptive Set Automata ωAcceptor

variable {na : NA.Buchi State Symbol} {mda : DA.Rabin (MacroState State) Symbol}

section BetweenAccepts

variable {ms : MacroState State} {as : List Symbol} {s : State} {x : List ℕ}

/-- If `x` is stable throughout the run of `mda` over `as`, then any state `s` whose host extends
`x` at the end of the run has a predecessor state `s0` such that the host of `s0` extends `x`
at the beginning of the run and there is an execution of `na` from `s0` to `s` over `as`. -/
theorem backward_stable (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hst : x.IsStableOver mda ms as) (hx : x.ExtendedByHost (mda.mtr ms as) s) :
    ∃ s0, x.ExtendedByHost ms s0 ∧ ∃ ss, na.Execution s0 as s ss := by
  induction as using List.reverseRecOn generalizing s with
  | nil => exact ⟨s, hx, _, .refl s⟩
  | append_singleton bs a ih =>
    obtain ⟨hst', hst1⟩ := hst.concat
    have hwf' := hs.macro_mtr_wellFormed ms bs hwf
    have hsafra := hwf'.stableTree_le_safraTree (hst' bs (List.prefix_refl bs))
    rw [FLTS.mtr_concat_eq] at hx
    obtain ⟨s1, h1, htr, hx1, -⟩ :=
      hs.tr_backward (mda.mtr ms bs) a hwf' hx.mem_states x hsafra hst1 hx.prefix_host
    obtain ⟨s0, hx0, ss, hex⟩ := ih hst' ⟨h1, hx1⟩
    exact ⟨s0, hx0, _, hex.concat htr⟩

/-- Suppos that after an `a`-step of `mda`, `x` is in the stable tree and extended by the host of
`s`, and either `x` is strictly extended by the host of `s` or `x` is an accepting path in `mda`.
Then `na` also has an `a`-step whose starting state `s0` has a host extending `x`, and
either `x` is strictly extended by the host of `s0` or `s` is an accepting state of `na`. -/
theorem backward_step (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hsafra : x ∈ ms.safraTree) {a : Symbol}
    (hst : x ∈ (mda.tr ms a).stableTree) (hx : x.ExtendedByHost (mda.tr ms a) s)
    (hcond : x ≠ (mda.tr ms a).host ⟨s, hx.mem_states⟩ ∨ x ∈ (mda.tr ms a).accept) :
    ∃ s0, ∃ hx0 : x.ExtendedByHost ms s0, na.Tr s0 a s ∧
      (x ≠ ms.host ⟨s0, hx0.mem_states⟩ ∨ s ∈ na.accept) := by
  obtain ⟨s0, h0, htr, hx0, hcase⟩ :=
    hs.tr_backward ms a hwf hx.mem_states x hsafra hst hx.prefix_host
  refine ⟨s0, ⟨h0, hx0⟩, htr, ?_⟩
  by_contra! hc
  obtain ⟨heq, hna⟩ := hc
  obtain ⟨hhost, hacc⟩ := hcase heq hna
  rcases hcond with hne | hin
  · exact hne hhost
  · exact hacc hin

/-- Suppos that `x` is stable over an `mda`-run over `as`, `x` is an accepting path before the run,
`x` is extended by the host of `s` after the run, and either `x` is strictly extended by the host
of `s` or is an accepting path after the run and `as` is not il.  Then there is a predecessor state
`s0` such that the host of `s0` extends `x` and there is an `na`-execution from `s0` to `s` which
contains an accepting state `≠ s0`.  The assumption `hcond` is complicated only because this
allows the inductive proof to work. -/
theorem backward_accept' (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hst : x.IsStableOver mda ms as) (hacc : x ∈ ms.accept)
    (hx : x.ExtendedByHost (mda.mtr ms as) s)
    (hcond : x ≠ (mda.mtr ms as).host ⟨s, hx.mem_states⟩ ∨ as ≠ [] ∧ x ∈ (mda.mtr ms as).accept) :
    ∃ s0, x.ExtendedByHost ms s0 ∧
      ∃ ss, na.Execution s0 as s ss ∧ ∃ t ∈ na.accept, t ∈ ss.tail := by
  induction as using List.reverseRecOn generalizing s with
  | nil =>
    rcases hcond with hne | ⟨hne, -⟩
    · exact absurd (ms.leaf_prefix_eq_self hx.mem_states (hwf.accept_leaves hacc)
        hx.prefix_host).symm hne
    · exact absurd rfl hne
  | append_singleton bs a ih =>
    obtain ⟨hst', hst1⟩ := hst.concat
    have hwf' := hs.macro_mtr_wellFormed ms bs hwf
    have hsafra := hwf'.stableTree_le_safraTree (hst' bs (List.prefix_refl bs))
    revert hx hcond
    rw [FLTS.mtr_concat_eq]
    intro hx hcond
    obtain ⟨s1, hx1, htr, hcase⟩ :=
      hs.backward_step hwf' hsafra hst1 hx (hcond.imp_right And.right)
    rcases hcase with hne1 | hfin
    · obtain ⟨s0, hx0, ss, hex, t, ht, hts⟩ := ih hst' hx1 (.inl hne1)
      exact ⟨s0, hx0, _, hex.concat htr, t, ht,
        List.tail_append_of_ne_nil hex.ss_ne_nil ▸ List.mem_append_left _ hts⟩
    · obtain ⟨s0, hx0, ss, hex⟩ := hs.backward_stable hwf hst' hx1
      exact ⟨s0, hx0, _, hex.concat htr, s, hfin,
        List.tail_append_singleton_of_ne_nil hex.ss_ne_nil ▸
          List.mem_append_right _ (List.mem_singleton_self s)⟩

/-- This theorem is the special case of `backward_accept'` which is actually used later.
It asserts the existence of an `na`-execution containing an accepting state corresponding to an
`mda`-execution over which a path `x` is stable and is accepting at the beginning and the end. -/
theorem backward_accept (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hst : x.IsStableOver mda ms as) (hacc : x ∈ ms.accept)
    (hx : x.ExtendedByHost (mda.mtr ms as) s)
    (hne : as ≠ []) (hacc' : x ∈ (mda.mtr ms as).accept) :
    ∃ s0, x.ExtendedByHost ms s0 ∧
      ∃ ss, na.Execution s0 as s ss ∧ ∃ t ∈ na.accept, t ∈ ss.tail :=
  hs.backward_accept' hwf hst hacc hx (.inr ⟨hne, hacc'⟩)

end BetweenAccepts

section InfiniteAccepts

variable {as : ωSequence Symbol}

/-- In any accepting run of `mda`, there exist a path `x` and infinitely many positions at which
`x` is an accepting path such that `x` is stable between any two such accepting positions. -/
theorem accept_infinitely (hs : SafraSpec na mda) (ha : Accepts mda as) :
    ∃ (x : List ℕ) (f : ℕ → ℕ), StrictMono f ∧
      ∀ k, let ms_k := mda.mtr mda.start (as.extract 0 (f k))
        x ∈ ms_k.accept ∧ x.IsStableOver mda ms_k (as.extract (f k) (f (k + 1))) := by
  obtain ⟨p, hp, hfreq, hev⟩ := ha
  rw [hs.pairs] at hp
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨f, hmono, hf⟩ :=
    Filter.extraction_of_frequently_atTop (hfreq.and_eventually (Filter.eventually_ge_atTop N))
  refine ⟨x, f, hmono, fun k => ?_⟩
  intro ms_k
  simp only [ms_k, DA.mtr_extract_eq_run]
  refine ⟨(hf k).1, fun bs hbs => ?_⟩
  have hlen : bs.length ≤ f (k + 1) - f k := by simpa using hbs.length_le
  rw [List.prefix_iff_eq_take.1 hbs, ωSequence.take_extract hlen,
    DA.mtr_run_extract_eq_run (Nat.le_add_right _ _)]
  simpa using hN _ ((hf k).2.trans (Nat.le_add_right _ _))

/-- The path `x` that is accepting infinitely often in an accepting run of `mda`. -/
noncomputable def acceptHost (hs : SafraSpec na mda) (ha : Accepts mda as) : List ℕ :=
  Classical.choose (hs.accept_infinitely ha)

/-- The infinite sequence of positions in an accepting run of `mda` at which `acceptHost`
is an accepting path. -/
noncomputable def acceptPos (hs : SafraSpec na mda) (ha : Accepts mda as) : ℕ → ℕ :=
  Classical.choose (Classical.choose_spec (hs.accept_infinitely ha))

/-- The macro-states at the positions in the sequence `acceptPos`. -/
noncomputable abbrev acceptMS (hs : SafraSpec na mda) (ha : Accepts mda as)
    (k : ℕ) : MacroState State :=
  mda.mtr mda.start (as.extract 0 (hs.acceptPos ha k))

/-- The segment of `as` from `hs.acceptPos ha k` to `hs.acceptPos ha (k + 1)`. -/
noncomputable abbrev acceptSeg (hs : SafraSpec na mda) (ha : Accepts mda as)
    (k : ℕ) : List Symbol :=
  as.extract (hs.acceptPos ha k) (hs.acceptPos ha (k + 1))

/-- The property characterizing `acceptHost`, `acceptPos`, `acceptMS`, and `acceptSeg`. -/
theorem accept_spec (hs : SafraSpec na mda) (ha : Accepts mda as) :
    StrictMono (hs.acceptPos ha) ∧
    ∀ k, hs.acceptHost ha ∈ (hs.acceptMS ha k).accept ∧
      (hs.acceptHost ha).IsStableOver mda (hs.acceptMS ha k) (hs.acceptSeg ha k) :=
  Classical.choose_spec (Classical.choose_spec (hs.accept_infinitely ha))

/-- `AcceptHostType k` is the type of `na`-states whose hosts equal `acceptHost`
in `acceptMS k`. -/
def AcceptHostType (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) : Type :=
  {s : State // ∃ h : s ∈ (hs.acceptMS ha k).states,
    (hs.acceptMS ha k).host ⟨s, h⟩ = hs.acceptHost ha}

/-- `AcceptHostType k` is finite as long as `State` is finite. -/
instance [Finite State] (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) :
    Finite (hs.AcceptHostType ha k) :=
  Subtype.finite

/-- `AcceptHostType k` is nonempty. -/
instance (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) :
    Nonempty (hs.AcceptHostType ha k) := by
  have hwf : (hs.acceptMS ha k).WellFormed := hs.macro_mtr_wellFormed _ _ hs.start_wellFormed
  obtain ⟨⟨s, h⟩, -, hx⟩ :=
    hwf.host_surjOn_safraTree (hwf.accept_leaves ((hs.accept_spec ha).2 k).1).left
  exact ⟨⟨s, h, hx⟩⟩

/-- For every `s : AcceptHostType (k + 1)`, there exist `s0 : AcceptHostType k` and an
`na`-execution from `s0` to `s` over `acceptSeg k` which contains an `na`-accepting state `≠ s0`. -/
theorem acceptHostType_backward (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ)
    (s : hs.AcceptHostType ha (k + 1)) :
    ∃ s0 : hs.AcceptHostType ha k,
    ∃ ss, na.Execution s0.val (hs.acceptSeg ha k) s.val ss ∧ ∃ u ∈ na.accept, u ∈ ss.tail := by
  obtain ⟨s, h, hx⟩ := s
  obtain ⟨hmono, hspec⟩ := hs.accept_spec ha
  have hlt := hmono (Nat.lt_succ_self k)
  have heq : mda.mtr (hs.acceptMS ha k) (hs.acceptSeg ha k) = hs.acceptMS ha (k + 1) := by
    simp only [acceptMS, DA.mtr_extract_eq_run]
    exact DA.mtr_run_extract_eq_run hlt.le
  have hacc' := (hspec (k + 1)).1
  revert h hx hacc'
  rw [← heq]
  intro h hx hacc'
  have hwf : (hs.acceptMS ha k).WellFormed := hs.macro_mtr_wellFormed _ _ hs.start_wellFormed
  obtain ⟨s0, hx0, hrest⟩ := hs.backward_accept hwf (hspec k).2 (hspec k).1
    ⟨h, hx ▸ List.prefix_refl _⟩ (by simpa using hlt) hacc'
  exact ⟨⟨s0, hx0.mem_states, (hs.acceptMS ha k).leaf_prefix_eq_self hx0.mem_states
    (hwf.accept_leaves (hspec k).1) hx0.prefix_host⟩, hrest⟩

/-- The existential witness of `acceptHostType_backward`: a predecessor of a state hosted by
`acceptHost` at `acceptPos (k + 1)` that is hosted by `acceptHost` at `acceptPos k`. -/
noncomputable def backwardStep (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ)
    (s : hs.AcceptHostType ha (k + 1)) : hs.AcceptHostType ha k :=
  Classical.choose (hs.acceptHostType_backward ha k s)

/-- The property characterizing `backwardStep k`. -/
theorem backwardStep_spec (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ)
    (s : hs.AcceptHostType ha (k + 1)) :
    ∃ ss, na.Execution (hs.backwardStep ha k s).val (hs.acceptSeg ha k) s.val ss ∧
      ∃ u ∈ na.accept, u ∈ ss.tail :=
  Classical.choose_spec (hs.acceptHostType_backward ha k s)

/-- The existence of an infinite sequence of states of `na`, each reaching the next one via an
`na`-execution over an `acceptSeg` segment of `as`, which visits an accepting state of `na`.
This proof needs the König's lemma. -/
theorem na_accept_infinitely [Finite State] (hs : SafraSpec na mda) (ha : Accepts mda as) :
    ∃ ts : ℕ → State,
    ∀ k, ts k ∈ (hs.acceptMS ha k).states ∧
      ∃ ss, na.Execution (ts k) (hs.acceptSeg ha k) (ts (k + 1)) ss ∧
        ∃ s ∈ na.accept, s ∈ ss.tail := by
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_succ_of_forall_finite (α := hs.AcceptHostType ha)
    (hs.backwardStep ha) (fun _ _ ↦ Set.toFinite _)
  refine ⟨fun k ↦ (f k).val, fun k ↦ ⟨(f k).property.choose, ?_⟩⟩
  simpa only [hf k] using hs.backwardStep_spec ha k (f (k + 1))

open scoped ωSequence in
/-- There is an infinite `na`-execution over the suffix of `as` starting at `acceptPos 0` that
starts from a state in `acceptMS 0` and visits accepting states of `na` infinitely often. -/
theorem na_accept_execution [Finite State] (hs : SafraSpec na mda) (ha : Accepts mda as) :
    ∃ ss, ss 0 ∈ (hs.acceptMS ha 0).states ∧ na.OmegaExecution ss (as.drop (hs.acceptPos ha 0)) ∧
      ∃ᶠ k in Filter.atTop, ss k ∈ na.accept := by
  have : Inhabited Symbol := ⟨as 0⟩
  have hmono := (hs.accept_spec ha).1
  obtain ⟨ts', hts⟩ := hs.na_accept_infinitely ha
  choose sls' hsls u hu husls using fun k ↦ (hts k).2
  have : Inhabited State := ⟨ts' 0⟩
  let ts := ωSequence.mk ts'
  let sls := ωSequence.mk sls'
  -- The segment boundaries relative to `acceptPos 0`.
  let g : ℕ → ℕ := fun k ↦ hs.acceptPos ha k - hs.acceptPos ha 0
  have hge : ∀ k, hs.acceptPos ha 0 ≤ hs.acceptPos ha k := fun k ↦ hmono.monotone (Nat.zero_le k)
  have hg : StrictMono g := Nat.base_zero_strictMono hmono
  have hexec : ∀ k, na.Execution (ts k) ((as.drop (hs.acceptPos ha 0)).toSegs g k)
      (ts (k + 1)) (sls k) := fun k ↦ by
    rw [ωSequence.toSegs_def, ωSequence.extract_drop]
    simp only [g, Nat.add_sub_cancel' (hge k), Nat.add_sub_cancel' (hge (k + 1))]
    exact hsls k
  have hpos : ∀ k, 0 < ((as.drop (hs.acceptPos ha 0)).toSegs g k).length := fun k ↦ by
    simpa [ωSequence.toSegs_def] using hg (Nat.lt_succ_self k)
  have htpos : ∀ k, 0 < ((sls.map List.tail) k).length := fun k ↦ by
    simpa [(hexec k).length] using hpos k
  refine ⟨ts 0 ::ω (sls.map List.tail).flatten, (hts 0).1, ?_, ?_⟩
  · have := LTS.OmegaExecution.flatten_execution'' hexec hpos
    rwa [ωSequence.strictMono_flatten hg (by simp [g])] at this
  · refine Filter.frequently_atTop.2 fun N ↦ ?_
    obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.1 (husls N)
    have : N ≤ _ := (ωSequence.cumLen_strictMono htpos).id_le N
    refine ⟨(sls.map List.tail).cumLen N + i + 1, by lia, ?_⟩
    rw [ωSequence.get_succ_cons, ωSequence.flatten_get_add (sls.map List.tail) hi htpos]
    exact hui ▸ hu N

/-- The existence of a finite `na`-execution from a starting state to any state in `acceptMS 0`. -/
theorem na_accept_start (hs : SafraSpec na mda) (ha : Accepts mda as) {s : State}
    (h : s ∈ (hs.acceptMS ha 0).states) :
    ∃ s0 ∈ na.start, ∃ ss, na.Execution s0 (as.extract 0 (hs.acceptPos ha 0)) s ss := by
  rw [hs.macro_mtr_states, hs.start_states, LTS.mem_foldl_setImage] at h
  obtain ⟨s0, hs0, hmtr⟩ := h
  exact ⟨s0, hs0, LTS.Execution.of_mTr hmtr⟩

/-- If an ω-word is accepted by the Rabin automaton `mda`, then it is also accepted by
the Büchi automaton `na`, provided that `na` and `mda` satisfy `SafraSpec`. -/
theorem safraSpec_sound [Finite State] (hs : SafraSpec na mda)
    (h : Accepts mda as) : Accepts na as := by
  obtain ⟨ss, hss0, hss, hfreq⟩ := hs.na_accept_execution h
  obtain ⟨s0, hs0, sl0, hsl0⟩ := hs.na_accept_start h hss0
  obtain ⟨ss', hss', hss'0, -, hdrop⟩ := LTS.OmegaExecution.append hsl0.to_mTr hss rfl
  rw [ωSequence.append_extract_drop] at hss'
  refine ⟨ss', ⟨hss'0 ▸ hs0, hss'⟩, Filter.frequently_atTop.2 fun N ↦ ?_⟩
  obtain ⟨k, hk, hacc⟩ := Filter.frequently_atTop.1 hfreq N
  refine ⟨hs.acceptPos h 0 + k, by lia, ?_⟩
  rwa [← hdrop, ωSequence.get_drop, ωSequence.length_extract, Nat.sub_zero] at hacc

end InfiniteAccepts

end Cslib.SafraConstruction.SafraSpec
