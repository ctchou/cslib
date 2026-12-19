/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.SafraConstruction.SafraSpec

import Mathlib.Order.KonigLemma

/-! # Soundness of the Safra construction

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

/-- This is a technical lemma for one step of execution:
Suppos that after an `a`-step of `mda`, `x` is in the stable tree and extended by the host of
`s`, and either `x` is strictly extended by the host of `s` or `x` is an accepting path in `mda`.
Then `na` also has an `a`-step whose starting state `s0` has a host extending `x`, and
either `x` is strictly extended by the host of `s0` or `s` is an accepting state of `na`. -/
lemma backward_step (hs : SafraSpec na mda) (hwf : ms.WellFormed)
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

/-- If `x` is accepting (hence a leaf) at `ms` and stable throughout the run of `mda` from `ms` on
`as`, then every state hosted strictly below `x` at the end is reached from the label of `x` at the
start by an execution that visits an accepting state of `na` after its first state. -/
theorem backward_below (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hst : x.IsStableOver mda ms as) (hacc : x ∈ ms.accept)
    (hx : x.ExtendedByHost (mda.mtr ms as) s)
    (hne : x ≠ (mda.mtr ms as).host ⟨s, hx.mem_states⟩) :
    ∃ s0, x.ExtendedByHost ms s0 ∧
      ∃ ss, na.Execution s0 as s ss ∧ ∃ t ∈ na.accept, t ∈ ss.tail := by
  induction as using List.reverseRecOn generalizing s with
  | nil =>
    exact absurd (ms.leaf_prefix_eq_self hx.mem_states (hwf.accept_leaves hacc)
      hx.prefix_host).symm hne
  | append_singleton bs a ih =>
    obtain ⟨hst', hst1⟩ := hst.concat
    have hwf' := hs.macro_mtr_wellFormed ms bs hwf
    have hsafra := hwf'.stableTree_le_safraTree (hst' bs (List.prefix_refl bs))
    revert hx hne
    rw [FLTS.mtr_concat_eq]
    intro hx hne
    obtain ⟨s1, hx1, htr, hcase⟩ := hs.backward_step hwf' hsafra hst1 hx (.inl hne)
    rcases hcase with hne1 | hfin
    · obtain ⟨s0, hx0, ss, hex, t, ht, hts⟩ := ih hst' hx1 hne1
      exact ⟨s0, hx0, _, hex.concat htr, t, ht,
        List.tail_append_of_ne_nil hex.ss_ne_nil ▸ List.mem_append_left _ hts⟩
    · obtain ⟨s0, hx0, ss, hex⟩ := hs.backward_stable hwf hst' hx1
      exact ⟨s0, hx0, _, hex.concat htr, s, hfin,
        List.tail_append_singleton_of_ne_nil hex.ss_ne_nil ▸
          List.mem_append_right _ (List.mem_singleton_self s)⟩

/-- If `x` is accepting at `ms` and at the end of a nonempty run of `mda` from `ms` on `as`, and
stable throughout, then every state in the label of `x` at the end is reached from the label of `x`
at the start by an execution that visits an accepting state of `na` after its first state. -/
theorem backward_accept (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hst : x.IsStableOver mda ms as) (hacc : x ∈ ms.accept)
    (hx : x.ExtendedByHost (mda.mtr ms as) s)
    (hne : as ≠ []) (hacc' : x ∈ (mda.mtr ms as).accept) :
    ∃ s0, x.ExtendedByHost ms s0 ∧
      ∃ ss, na.Execution s0 as s ss ∧ ∃ t ∈ na.accept, t ∈ ss.tail := by
  obtain ⟨bs, a, rfl⟩ : ∃ bs a, as = bs ++ [a] :=
    ⟨as.dropLast, as.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨hst', hst1⟩ := hst.concat
  have hwf' := hs.macro_mtr_wellFormed ms bs hwf
  have hsafra := hwf'.stableTree_le_safraTree (hst' bs (List.prefix_refl bs))
  rw [FLTS.mtr_concat_eq] at hx hacc'
  obtain ⟨s1, hx1, htr, hcase⟩ := hs.backward_step hwf' hsafra hst1 hx (.inr hacc')
  rcases hcase with hne1 | hfin
  · obtain ⟨s0, hx0, ss, hex, t, ht, hts⟩ := hs.backward_below hwf hst' hacc hx1 hne1
    exact ⟨s0, hx0, _, hex.concat htr, t, ht,
      List.tail_append_of_ne_nil hex.ss_ne_nil ▸ List.mem_append_left _ hts⟩
  · obtain ⟨s0, hx0, ss, hex⟩ := hs.backward_stable hwf hst' hx1
    exact ⟨s0, hx0, _, hex.concat htr, s, hfin,
      List.tail_append_singleton_of_ne_nil hex.ss_ne_nil ▸
        List.mem_append_right _ (List.mem_singleton_self s)⟩

end BetweenAccepts

section InfiniteAccepts

variable {as : ωSequence Symbol}

theorem accept_infinitely
    (hs : SafraSpec na mda) (ha : Accepts mda as) :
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

noncomputable def acceptHost (hs : SafraSpec na mda) (ha : Accepts mda as) : List ℕ :=
  Classical.choose (hs.accept_infinitely ha)

noncomputable def acceptPos (hs : SafraSpec na mda) (ha : Accepts mda as) : ℕ → ℕ :=
  Classical.choose (Classical.choose_spec (hs.accept_infinitely ha))

noncomputable abbrev acceptMS (hs : SafraSpec na mda) (ha : Accepts mda as)
    (k : ℕ) : MacroState State :=
  mda.mtr mda.start (as.extract 0 (hs.acceptPos ha k))

theorem accept_spec (hs : SafraSpec na mda) (ha : Accepts mda as) :
    StrictMono (hs.acceptPos ha) ∧
      ∀ k, hs.acceptHost ha ∈ (hs.acceptMS ha k).accept ∧
        (hs.acceptHost ha).IsStableOver mda (hs.acceptMS ha k)
          (as.extract (hs.acceptPos ha k) (hs.acceptPos ha (k + 1))) :=
  Classical.choose_spec (Classical.choose_spec (hs.accept_infinitely ha))

theorem acceptMS_host_exists (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) :
    ∃ s, ∃ h : s ∈ (hs.acceptMS ha k).states,
      (hs.acceptMS ha k).host ⟨s, h⟩ = hs.acceptHost ha := by
  have hl := (hs.macro_mtr_wellFormed _ _ hs.start_wellFormed).accept_leaves
    ((hs.accept_spec ha).2 k).1
  obtain ⟨_, ⟨⟨s, h⟩, rfl⟩, hp⟩ := hl.1
  exact ⟨s, h, (hs.acceptMS ha k).leaf_prefix_eq_self h hl hp⟩

theorem acceptMS_backward (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) {s : State}
    (h : s ∈ (hs.acceptMS ha (k + 1)).states)
    (hx : (hs.acceptMS ha (k + 1)).host ⟨s, h⟩ = hs.acceptHost ha) :
    ∃ s0, ∃ h0 : s0 ∈ (hs.acceptMS ha k).states,
      (hs.acceptMS ha k).host ⟨s0, h0⟩ = hs.acceptHost ha ∧
      ∃ ss, na.Execution s0 (as.extract (hs.acceptPos ha k) (hs.acceptPos ha (k + 1))) s ss ∧
        ∃ t ∈ na.accept, t ∈ ss.tail := by
  obtain ⟨hmono, hspec⟩ := hs.accept_spec ha
  have hlt := hmono (Nat.lt_succ_self k)
  have heq : mda.mtr (hs.acceptMS ha k) (as.extract (hs.acceptPos ha k) (hs.acceptPos ha (k + 1)))
      = hs.acceptMS ha (k + 1) := by
    simp only [acceptMS, DA.mtr_extract_eq_run]
    exact DA.mtr_run_extract_eq_run hlt.le
  have hacc' := (hspec (k + 1)).1
  revert h hx hacc'
  rw [← heq]
  intro h hx hacc'
  have hwf : (hs.acceptMS ha k).WellFormed := hs.macro_mtr_wellFormed _ _ hs.start_wellFormed
  obtain ⟨s0, hx0, hrest⟩ := hs.backward_accept hwf (hspec k).2 (hspec k).1
    ⟨h, hx ▸ List.prefix_refl _⟩ (by simpa using hlt) hacc'
  exact ⟨s0, hx0.mem_states, (hs.acceptMS ha k).leaf_prefix_eq_self hx0.mem_states
    (hwf.accept_leaves (hspec k).1) hx0.prefix_host, hrest⟩

def AcceptType (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) : Type :=
  {s : State // ∃ h : s ∈ (hs.acceptMS ha k).states,
    (hs.acceptMS ha k).host ⟨s, h⟩ = hs.acceptHost ha}

instance [Finite State] (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) :
    Finite (hs.AcceptType ha k) :=
  Subtype.finite

instance (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) :
    Nonempty (hs.AcceptType ha k) :=
  let ⟨s, h, hx⟩ := hs.acceptMS_host_exists ha k
  ⟨⟨s, h, hx⟩⟩

/-- The existential witness of `acceptMS_backward`: a predecessor of a state hosted by
`acceptHost` at `acceptPos (k + 1)` that is hosted by `acceptHost` at `acceptPos k`. -/
noncomputable def backwardStep (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ)
    (t : hs.AcceptType ha (k + 1)) : hs.AcceptType ha k :=
  let hb := hs.acceptMS_backward ha k t.property.choose t.property.choose_spec
  ⟨Classical.choose hb, Classical.choose (Classical.choose_spec hb),
    (Classical.choose_spec (Classical.choose_spec hb)).1⟩

theorem backwardStep_spec (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ)
    (t : hs.AcceptType ha (k + 1)) :
    ∃ ss, na.Execution (hs.backwardStep ha k t).val
        (as.extract (hs.acceptPos ha k) (hs.acceptPos ha (k + 1))) t.val ss ∧
      ∃ u ∈ na.accept, u ∈ ss.tail :=
  (Classical.choose_spec (Classical.choose_spec
    (hs.acceptMS_backward ha k t.property.choose t.property.choose_spec))).2

/-- Iterating `backwardStep` from `AcceptType j` back to `AcceptType i`. -/
noncomputable def backwardIter (hs : SafraSpec na mda) (ha : Accepts mda as) {i j : ℕ}
    (hij : i ≤ j) : hs.AcceptType ha j → hs.AcceptType ha i :=
  Nat.leRec (motive := fun j _ => hs.AcceptType ha j → hs.AcceptType ha i) id
    (fun k _ f => f ∘ hs.backwardStep ha k) hij

theorem backwardIter_refl (hs : SafraSpec na mda) (ha : Accepts mda as) {i : ℕ}
    (a : hs.AcceptType ha i) : hs.backwardIter ha (le_refl i) a = a := by
  simp [backwardIter]

theorem backwardIter_succ (hs : SafraSpec na mda) (ha : Accepts mda as) {i k : ℕ}
    (hik : i ≤ k) (a : hs.AcceptType ha (k + 1)) :
    hs.backwardIter ha (hik.trans (Nat.le_succ k)) a =
      hs.backwardIter ha hik (hs.backwardStep ha k a) := by
  simp only [backwardIter]
  rw [Nat.leRec_succ _ _ hik]
  rfl

theorem backwardIter_trans (hs : SafraSpec na mda) (ha : Accepts mda as) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (a : hs.AcceptType ha k) :
    hs.backwardIter ha hij (hs.backwardIter ha hjk a) =
      hs.backwardIter ha (hij.trans hjk) a := by
  induction k, hjk using Nat.le_induction with
  | base => rw [backwardIter_refl]
  | succ k hjk ih =>
    rw [hs.backwardIter_succ ha hjk, ih, ← hs.backwardIter_succ ha (hij.trans hjk)]

/-- An infinite sequence of states of `na`, each reaching the next one via an execution over the
segment between consecutive accepting positions, which visits an accepting state of `na`. -/
theorem na_accept_infinitely [Finite State] (hs : SafraSpec na mda) (ha : Accepts mda as) :
    ∃ ts : ℕ → State,
    ∀ k, ts k ∈ (hs.acceptMS ha k).states ∧
      ∃ ss, na.Execution (ts k) (as.extract (hs.acceptPos ha k) (hs.acceptPos ha (k + 1)))
        (ts (k + 1)) ss ∧ ∃ s ∈ na.accept, s ∈ ss.tail := by
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := hs.AcceptType ha)
    (fun hij => hs.backwardIter ha hij) (fun _ => hs.backwardIter_refl ha)
    (fun _ _ _ => hs.backwardIter_trans ha) (fun _ _ => Set.toFinite _)
  refine ⟨fun k => (f k).val, fun k => ?_⟩
  have hstep : hs.backwardStep ha k (f (k + 1)) = f k := by
    rw [← hf (Nat.le_succ k), ← hs.backwardIter_refl ha (hs.backwardStep ha k _),
      ← hs.backwardIter_succ ha (le_refl k)]
  obtain ⟨ss, hex, u, hu, hus⟩ := hs.backwardStep_spec ha k (f (k + 1))
  rw [hstep] at hex
  exact ⟨(f k).property.choose, ss, hex, u, hu, hus⟩

theorem na_accept_start (hs : SafraSpec na mda) (ha : Accepts mda as) {s : State}
    (h : s ∈ (hs.acceptMS ha 0).states) :
    ∃ s0 ∈ na.start, ∃ ss, na.Execution s0 (as.extract 0 (hs.acceptPos ha 0)) s ss := by
  rw [hs.macro_mtr_states, hs.start_states, LTS.mem_foldl_setImage] at h
  obtain ⟨s0, hs0, hmtr⟩ := h
  exact ⟨s0, hs0, LTS.Execution.of_mTr hmtr⟩

open scoped ωSequence in
theorem safraSpec_sound [Finite State] (hs : SafraSpec na mda)
    (h : Accepts mda as) : Accepts na as := by
  have : Inhabited Symbol := ⟨as 0⟩
  have hmono := (hs.accept_spec h).1
  obtain ⟨ts, hts⟩ := hs.na_accept_infinitely h
  choose sl hsl u hu husl using fun k => (hts k).2
  obtain ⟨s0, hs0, sl0, hsl0⟩ := hs.na_accept_start h (hts 0).1
  -- The segment boundaries: `0` followed by `acceptPos 1, acceptPos 2, ...`.
  let g : ℕ → ℕ := fun k => match k with
    | 0 => 0
    | k + 1 => hs.acceptPos h (k + 1)
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun k => by
    cases k with
    | zero => exact (Nat.zero_le _).trans_lt (hmono (Nat.lt_succ_self 0))
    | succ k => exact hmono (Nat.lt_succ_self _)
  let ts' : ωSequence State := ⟨fun k => match k with
    | 0 => s0
    | k + 1 => ts (k + 1)⟩
  let sls : ωSequence (List State) := ⟨fun k => match k with
    | 0 => sl0 ++ (sl 0).tail
    | k + 1 => sl (k + 1)⟩
  have hexec : ∀ k, na.Execution (ts' k) (as.toSegs g k) (ts' (k + 1)) (sls k) := by
    intro k
    cases k with
    | zero =>
      have := hsl0.comp (hsl 0)
      rwa [ωSequence.append_extract_extract (Nat.zero_le _)
        (hmono (Nat.lt_succ_self 0)).le] at this
    | succ k => exact hsl (k + 1)
  have hpos : ∀ k, 0 < (as.toSegs g k).length := fun k => by
    simpa [ωSequence.toSegs_def] using hg (Nat.lt_succ_self k)
  have : Inhabited State := ⟨s0⟩
  have htpos : ∀ k, 0 < ((sls.map List.tail) k).length := fun k ↦ by
    simpa [(hexec k).length] using hpos k
  refine ⟨ts' 0 ::ω (sls.map List.tail).flatten, ⟨hs0, ?_⟩, ?_⟩
  · have := LTS.OmegaExecution.flatten_execution'' hexec hpos
    rwa [ωSequence.strictMono_flatten hg rfl] at this
  · refine Filter.frequently_atTop.2 fun N ↦ ?_
    obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.1 (husl (N + 1))
    have : N + 1 ≤ _ := (ωSequence.cumLen_strictMono htpos).id_le (N + 1)
    refine ⟨(sls.map List.tail).cumLen (N + 1) + i + 1, by lia, ?_⟩
    rw [ωSequence.get_succ_cons, ωSequence.flatten_get_add (sls.map List.tail) hi htpos]
    exact hui ▸ hu (N + 1)

end InfiniteAccepts

end Cslib.SafraConstruction.SafraSpec
