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

namespace Cslib.SafraConstruction

open Descriptive Set Automata ωAcceptor

variable {State : Type} {Symbol : Type*}
  {na : NA.Buchi State Symbol} {mda : DA.Rabin (MacroState State) Symbol}

section BetweenAccepts

variable {ms : MacroState State} {as : List Symbol} {s : State} {x : List ℕ}

abbrev IsStableOver (mda : DA.Rabin (MacroState State) Symbol)
    (ms : MacroState State) (as : List Symbol) (x : List ℕ) : Prop :=
  ∀ bs, bs <+: as → x ∈ (mda.mtr ms bs).stableTree

/-- If `x` is stable throughout the run of `mda` from `ms` on `as`, then every state in the label
of `x` at the end has a predecessor in the label of `x` at the start. -/
theorem backward_stable (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hst : IsStableOver mda ms as x)
    (h : s ∈ (mda.mtr ms as).states) (hx : x <+: (mda.mtr ms as).host ⟨s, h⟩) :
    ∃ s0, ∃ h0 : s0 ∈ ms.states, x <+: ms.host ⟨s0, h0⟩ ∧
      ∃ ss, na.Execution s0 as s ss := by
  induction as using List.reverseRecOn generalizing s with
  | nil => exact ⟨s, h, hx, _, .refl s⟩
  | append_singleton bs a ih =>
    have hst' : IsStableOver mda ms bs x :=
      fun bs' hbs' => hst bs' (hbs'.trans (List.prefix_append bs [a]))
    have hsafra : x ∈ (mda.mtr ms bs).safraTree :=
      (macro_mtr_wellFormed hs ms bs hwf).stableTree_le_safraTree
        (hst' bs (List.prefix_refl bs))
    have hst1 : x ∈ (mda.tr (mda.mtr ms bs) a).stableTree := by
      rw [← FLTS.mtr_concat_eq]; exact hst _ (List.prefix_refl _)
    revert h hx
    rw [FLTS.mtr_concat_eq]
    intro h hx
    obtain ⟨s1, h1, htr, hx1, -⟩ := hs.tr_backward (mda.mtr ms bs) a h x hsafra hst1 hx
    obtain ⟨s0, h0, hx0, ss, hex⟩ := ih hst' h1 hx1
    exact ⟨s0, h0, hx0, _, hex.comp (LTS.Execution.of_tr htr)⟩

/-- One step of the backward analysis: if `x` is stable at the last two macro states of the run of
`mda` from `ms` on `bs ++ [a]`, and `s` is in the label of `x` at the end, with `s` hosted strictly
below `x` or `x` accepting, then `s` has an `a`-predecessor `s1` in the label of `x` after `bs`,
which is hosted strictly below `x` unless `s` is an accepting state of `na`. -/
theorem backward_step (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    {bs : List Symbol} {a : Symbol} (hst : IsStableOver mda ms (bs ++ [a]) x)
    (h : s ∈ (mda.mtr ms (bs ++ [a])).states)
    (hx : x <+: (mda.mtr ms (bs ++ [a])).host ⟨s, h⟩)
    (hcond : x ≠ (mda.mtr ms (bs ++ [a])).host ⟨s, h⟩ ∨
      x ∈ (mda.mtr ms (bs ++ [a])).accept) :
    ∃ s1, ∃ h1 : s1 ∈ (mda.mtr ms bs).states, na.Tr s1 a s ∧
      x <+: (mda.mtr ms bs).host ⟨s1, h1⟩ ∧
      (x ≠ (mda.mtr ms bs).host ⟨s1, h1⟩ ∨ s ∈ na.accept) := by
  have hsafra : x ∈ (mda.mtr ms bs).safraTree :=
    (macro_mtr_wellFormed hs ms bs hwf).stableTree_le_safraTree
      (hst bs (List.prefix_append bs [a]))
  have hst1 : x ∈ (mda.tr (mda.mtr ms bs) a).stableTree := by
    rw [← FLTS.mtr_concat_eq]; exact hst _ (List.prefix_refl _)
  revert h hx hcond
  rw [FLTS.mtr_concat_eq]
  intro h hx hcond
  obtain ⟨s1, h1, htr, hx1, hcase⟩ := hs.tr_backward (mda.mtr ms bs) a h x hsafra hst1 hx
  refine ⟨s1, h1, htr, hx1, ?_⟩
  by_contra! hc
  obtain ⟨heq, hna⟩ := hc
  obtain ⟨hhost, hacc⟩ := hcase heq hna
  rcases hcond with hne | hin
  · exact hne hhost
  · exact hacc hin

/-- Appending one transition to an execution preserves visiting an accepting state of `na` after
the first state, and creates such a visit if the new last state is accepting. -/
theorem execution_extend_accept {s0 s1 s : State} {bs : List Symbol} {a : Symbol}
    {ss : List State} (hex : na.Execution s0 bs s1 ss) (htr : na.Tr s1 a s)
    (hacc : ∃ t ∈ na.accept, t ∈ ss.tail ∨ t = s) :
    ∃ ss', na.Execution s0 (bs ++ [a]) s ss' ∧ ∃ t ∈ na.accept, t ∈ ss'.tail := by
  obtain ⟨t, ht, hts⟩ := hacc
  refine ⟨_, hex.comp (LTS.Execution.of_tr htr), t, ht, ?_⟩
  rw [List.tail_append_of_ne_nil hex.ss_ne_nil]
  rcases hts with hts | rfl
  · exact List.mem_append_left _ hts
  · simp

/-- If `x` is accepting (hence a leaf) at `ms` and stable throughout the run of `mda` from `ms` on
`as`, then every state hosted strictly below `x` at the end is reached from the label of `x` at the
start by an execution that visits an accepting state of `na` after its first state. -/
theorem backward_below (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hst : IsStableOver mda ms as x) (hacc : x ∈ ms.accept)
    (h : s ∈ (mda.mtr ms as).states) (hx : x <+: (mda.mtr ms as).host ⟨s, h⟩)
    (hne : x ≠ (mda.mtr ms as).host ⟨s, h⟩) :
    ∃ s0, ∃ h0 : s0 ∈ ms.states, ms.host ⟨s0, h0⟩ = x ∧
      ∃ ss, na.Execution s0 as s ss ∧ ∃ t ∈ na.accept, t ∈ ss.tail := by
  induction as using List.reverseRecOn generalizing s with
  | nil => exact absurd (ms.leaf_prefix_eq_self h (hwf.accept_leaves hacc) hx).symm hne
  | append_singleton bs a ih =>
    obtain ⟨s1, h1, htr, hx1, hcase⟩ := backward_step hs hwf hst h hx (.inl hne)
    have hst' : IsStableOver mda ms bs x :=
      fun cs hcs => hst cs (hcs.trans (List.prefix_append bs [a]))
    rcases hcase with hne1 | hfin
    · obtain ⟨s0, h0, hx0, ss, hex, t, ht, hts⟩ := ih hst' h1 hx1 hne1
      exact ⟨s0, h0, hx0, execution_extend_accept hex htr ⟨t, ht, .inl hts⟩⟩
    · obtain ⟨s0, h0, hx0, ss, hex⟩ := backward_stable hs hwf hst' h1 hx1
      exact ⟨s0, h0, ms.leaf_prefix_eq_self h0 (hwf.accept_leaves hacc) hx0,
        execution_extend_accept hex htr ⟨s, hfin, .inr rfl⟩⟩

/-- If `x` is accepting at `ms` and at the end of a nonempty run of `mda` from `ms` on `as`, and
stable throughout, then every state in the label of `x` at the end is reached from the label of `x`
at the start by an execution that visits an accepting state of `na` after its first state. -/
theorem backward_accept (hs : SafraSpec na mda) (hwf : ms.WellFormed)
    (hst : IsStableOver mda ms as x) (hacc : x ∈ ms.accept)
    (h : s ∈ (mda.mtr ms as).states) (hx : x <+: (mda.mtr ms as).host ⟨s, h⟩)
    (hne : as ≠ []) (hacc' : x ∈ (mda.mtr ms as).accept) :
    ∃ s0, ∃ h0 : s0 ∈ ms.states, ms.host ⟨s0, h0⟩ = x ∧
      ∃ ss, na.Execution s0 as s ss ∧ ∃ t ∈ na.accept, t ∈ ss.tail := by
  obtain ⟨bs, a, rfl⟩ : ∃ bs a, as = bs ++ [a] :=
    ⟨as.dropLast, as.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  obtain ⟨s1, h1, htr, hx1, hcase⟩ := backward_step hs hwf hst h hx (.inr hacc')
  have hst' : IsStableOver mda ms bs x :=
    fun cs hcs => hst cs (hcs.trans (List.prefix_append bs [a]))
  rcases hcase with hne1 | hfin
  · obtain ⟨s0, h0, hx0, ss, hex, t, ht, hts⟩ := backward_below hs hwf hst' hacc h1 hx1 hne1
    exact ⟨s0, h0, hx0, execution_extend_accept hex htr ⟨t, ht, .inl hts⟩⟩
  · obtain ⟨s0, h0, hx0, ss, hex⟩ := backward_stable hs hwf hst' h1 hx1
    exact ⟨s0, h0, ms.leaf_prefix_eq_self h0 (hwf.accept_leaves hacc) hx0,
      execution_extend_accept hex htr ⟨s, hfin, .inr rfl⟩⟩

end BetweenAccepts

section InfiniteAccepts

variable {as : ωSequence Symbol}

theorem accept_infinitely
    (hs : SafraSpec na mda) (ha : Accepts mda as) :
    ∃ (x : List ℕ) (f : ℕ → ℕ), StrictMono f ∧
      ∀ k, let ms_k := mda.mtr mda.start (as.extract 0 (f k))
        x ∈ ms_k.accept ∧ IsStableOver mda ms_k (as.extract (f k) (f (k + 1))) x := by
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
  Classical.choose (accept_infinitely hs ha)

noncomputable def acceptPos (hs : SafraSpec na mda) (ha : Accepts mda as) : ℕ → ℕ :=
  Classical.choose (Classical.choose_spec (accept_infinitely hs ha))

noncomputable abbrev acceptMS (hs : SafraSpec na mda) (ha : Accepts mda as)
    (k : ℕ) : MacroState State :=
  mda.mtr mda.start (as.extract 0 (acceptPos hs ha k))

theorem accept_spec (hs : SafraSpec na mda) (ha : Accepts mda as) :
    StrictMono (acceptPos hs ha) ∧
      ∀ k, acceptHost hs ha ∈ (acceptMS hs ha k).accept ∧
        IsStableOver mda (acceptMS hs ha k)
          (as.extract (acceptPos hs ha k) (acceptPos hs ha (k + 1))) (acceptHost hs ha) :=
  Classical.choose_spec (Classical.choose_spec (accept_infinitely hs ha))

theorem acceptMS_host_exists (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) :
    ∃ s, ∃ h : s ∈ (acceptMS hs ha k).states,
      (acceptMS hs ha k).host ⟨s, h⟩ = acceptHost hs ha := by
  have hl := (macro_mtr_wellFormed hs _ _ hs.start_wellFormed).accept_leaves
    ((accept_spec hs ha).2 k).1
  obtain ⟨_, ⟨⟨s, h⟩, rfl⟩, hp⟩ := hl.1
  exact ⟨s, h, (acceptMS hs ha k).leaf_prefix_eq_self h hl hp⟩

theorem acceptMS_backward (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) {s : State}
    (h : s ∈ (acceptMS hs ha (k + 1)).states)
    (hx : (acceptMS hs ha (k + 1)).host ⟨s, h⟩ = acceptHost hs ha) :
    ∃ s0, ∃ h0 : s0 ∈ (acceptMS hs ha k).states,
      (acceptMS hs ha k).host ⟨s0, h0⟩ = acceptHost hs ha ∧
      ∃ ss, na.Execution s0 (as.extract (acceptPos hs ha k) (acceptPos hs ha (k + 1))) s ss ∧
        ∃ t ∈ na.accept, t ∈ ss.tail := by
  obtain ⟨hmono, hspec⟩ := accept_spec hs ha
  have hlt := hmono (Nat.lt_succ_self k)
  have heq : mda.mtr (acceptMS hs ha k) (as.extract (acceptPos hs ha k) (acceptPos hs ha (k + 1)))
      = acceptMS hs ha (k + 1) := by
    simp only [acceptMS, DA.mtr_extract_eq_run]
    exact DA.mtr_run_extract_eq_run hlt.le
  have hacc' := (hspec (k + 1)).1
  revert h hx hacc'
  rw [← heq]
  intro h hx hacc'
  exact backward_accept hs (macro_mtr_wellFormed hs _ _ hs.start_wellFormed)
    (hspec k).2 (hspec k).1 h
    (hx ▸ List.prefix_refl _) (by simpa using hlt) hacc'

def AcceptType (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) : Type :=
  {s : State // ∃ h : s ∈ (acceptMS hs ha k).states,
    (acceptMS hs ha k).host ⟨s, h⟩ = acceptHost hs ha}

instance [Finite State] (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) :
    Finite (AcceptType hs ha k) :=
  Subtype.finite

instance (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ) :
    Nonempty (AcceptType hs ha k) :=
  let ⟨s, h, hx⟩ := acceptMS_host_exists hs ha k
  ⟨⟨s, h, hx⟩⟩

/-- The existential witness of `acceptMS_backward`: a predecessor of a state hosted by
`acceptHost` at `acceptPos (k + 1)` that is hosted by `acceptHost` at `acceptPos k`. -/
noncomputable def backwardStep (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ)
    (t : AcceptType hs ha (k + 1)) : AcceptType hs ha k :=
  let hb := acceptMS_backward hs ha k t.property.choose t.property.choose_spec
  ⟨Classical.choose hb, Classical.choose (Classical.choose_spec hb),
    (Classical.choose_spec (Classical.choose_spec hb)).1⟩

theorem backwardStep_spec (hs : SafraSpec na mda) (ha : Accepts mda as) (k : ℕ)
    (t : AcceptType hs ha (k + 1)) :
    ∃ ss, na.Execution (backwardStep hs ha k t).val
        (as.extract (acceptPos hs ha k) (acceptPos hs ha (k + 1))) t.val ss ∧
      ∃ u ∈ na.accept, u ∈ ss.tail :=
  (Classical.choose_spec (Classical.choose_spec
    (acceptMS_backward hs ha k t.property.choose t.property.choose_spec))).2

/-- Iterating `backwardStep` from `AcceptType j` back to `AcceptType i`. -/
noncomputable def backwardIter (hs : SafraSpec na mda) (ha : Accepts mda as) {i j : ℕ}
    (hij : i ≤ j) : AcceptType hs ha j → AcceptType hs ha i :=
  Nat.leRec (motive := fun j _ => AcceptType hs ha j → AcceptType hs ha i) id
    (fun k _ f => f ∘ backwardStep hs ha k) hij

theorem backwardIter_refl (hs : SafraSpec na mda) (ha : Accepts mda as) {i : ℕ}
    (a : AcceptType hs ha i) : backwardIter hs ha (le_refl i) a = a := by
  simp [backwardIter]

theorem backwardIter_succ (hs : SafraSpec na mda) (ha : Accepts mda as) {i k : ℕ}
    (hik : i ≤ k) (a : AcceptType hs ha (k + 1)) :
    backwardIter hs ha (hik.trans (Nat.le_succ k)) a =
      backwardIter hs ha hik (backwardStep hs ha k a) := by
  simp only [backwardIter]
  rw [Nat.leRec_succ _ _ hik]
  rfl

theorem backwardIter_trans (hs : SafraSpec na mda) (ha : Accepts mda as) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (a : AcceptType hs ha k) :
    backwardIter hs ha hij (backwardIter hs ha hjk a) =
      backwardIter hs ha (hij.trans hjk) a := by
  induction k, hjk using Nat.le_induction with
  | base => rw [backwardIter_refl]
  | succ k hjk ih =>
    rw [backwardIter_succ hs ha hjk, ih, ← backwardIter_succ hs ha (hij.trans hjk)]

/-- An infinite sequence of states of `na`, each reaching the next one via an execution over the
segment between consecutive accepting positions, which visits an accepting state of `na`. -/
theorem na_accept_infinitely [Finite State] (hs : SafraSpec na mda) (ha : Accepts mda as) :
    ∃ t : ℕ → State,
    ∀ k, t k ∈ (acceptMS hs ha k).states ∧
      ∃ ss, na.Execution (t k) (as.extract (acceptPos hs ha k) (acceptPos hs ha (k + 1)))
        (t (k + 1)) ss ∧ ∃ s ∈ na.accept, s ∈ ss := by
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := AcceptType hs ha)
    (fun hij => backwardIter hs ha hij) (fun _ => backwardIter_refl hs ha)
    (fun _ _ _ => backwardIter_trans hs ha) (fun _ _ => Set.toFinite _)
  refine ⟨fun k => (f k).val, fun k => ?_⟩
  have hstep : backwardStep hs ha k (f (k + 1)) = f k := by
    rw [← hf (Nat.le_succ k), ← backwardIter_refl hs ha (backwardStep hs ha k _),
      ← backwardIter_succ hs ha (le_refl k)]
  obtain ⟨ss, hex, u, hu, hus⟩ := backwardStep_spec hs ha k (f (k + 1))
  rw [hstep] at hex
  exact ⟨(f k).property.choose, ss, hex, u, hu, List.mem_of_mem_tail hus⟩

theorem na_accept_start (hs : SafraSpec na mda) (ha : Accepts mda as) {s : State}
    (h : s ∈ (acceptMS hs ha 0).states) :
    ∃ s0 ∈ na.start, ∃ ss, na.Execution s0 (as.extract 0 (acceptPos hs ha 0)) s ss := by
  rw [macro_mtr_states hs, hs.start_states, LTS.mem_foldl_setImage] at h
  obtain ⟨s0, hs0, hmtr⟩ := h
  exact ⟨s0, hs0, LTS.Execution.of_mTr hmtr⟩

theorem safraSpec_sound [Finite State] (hs : SafraSpec na mda)
    (h : Accepts mda as) : Accepts na as := by
  have : Inhabited Symbol := ⟨as 0⟩
  have hmono := (accept_spec hs h).1
  obtain ⟨t, ht⟩ := na_accept_infinitely hs h
  choose sl hsl u hu husl using fun k => (ht k).2
  obtain ⟨s0, hs0, sl0, hsl0⟩ := na_accept_start hs h (ht 0).1
  -- The segment boundaries: `0` followed by `acceptPos 1, acceptPos 2, ...`.
  let g : ℕ → ℕ := fun k => match k with
    | 0 => 0
    | k + 1 => acceptPos hs h (k + 1)
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun k => by
    cases k with
    | zero => exact (Nat.zero_le _).trans_lt (hmono (Nat.lt_succ_self 0))
    | succ k => exact hmono (Nat.lt_succ_self _)
  let ts : ωSequence State := ⟨fun k => match k with
    | 0 => s0
    | k + 1 => t (k + 1)⟩
  let sls : ωSequence (List State) := ⟨fun k => match k with
    | 0 => sl0 ++ (sl 0).tail
    | k + 1 => sl (k + 1)⟩
  have hexec : ∀ k, na.Execution (ts k) (as.toSegs g k) (ts (k + 1)) (sls k) := by
    intro k
    cases k with
    | zero =>
      have := hsl0.comp (hsl 0)
      rwa [ωSequence.append_extract_extract (Nat.zero_le _)
        (hmono (Nat.lt_succ_self 0)).le] at this
    | succ k => exact hsl (k + 1)
  have hpos : ∀ k, 0 < (as.toSegs g k).length := fun k => by
    simpa [ωSequence.toSegs_def] using hg (Nat.lt_succ_self k)
  obtain ⟨ss, hss, hseg⟩ := LTS.OmegaExecution.flatten_execution hexec hpos
  rw [ωSequence.strictMono_flatten hg rfl] at hss
  rw [ωSequence.segment_toSegs_cumLen hg rfl] at hseg
  -- Each state of the `k`-th segment, except the last one, occurs in `ss` from position `g k`.
  have hget : ∀ k i (hi : i < (as.toSegs g k).length),
      ss (g k + i) = (sls k)[i]'(by have := (hexec k).length; lia) := by
    intro k i hi
    have hi' : i < g (k + 1) - g k := by simpa [ωSequence.toSegs_def] using hi
    rw [← ωSequence.get_extract hi']
    simp only [hseg k, List.getElem_take]
  -- Every state of the `k`-th segment occurs in `ss` at or after position `g k`.
  have hmem : ∀ k, ∀ x ∈ sls k, ∃ n ≥ g k, ss n = x := by
    intro k x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hlen := (hexec k).length
    rcases Nat.lt_or_ge i (as.toSegs g k).length with hlt | hge
    · exact ⟨g k + i, Nat.le_add_right _ _, hget k i hlt⟩
    · have hi : i = (as.toSegs g k).length := by lia
      subst hi
      refine ⟨g (k + 1) + 0, (hg.monotone (Nat.le_succ k)).trans (Nat.le_add_right _ _), ?_⟩
      rw [hget (k + 1) 0 (hpos _), (hexec (k + 1)).start, (hexec k).last']
  refine ⟨ss, ⟨?_, hss⟩, ?_⟩
  · have := hget 0 0 (hpos 0)
    rw [(hexec 0).start] at this
    simpa [g, ts] using this ▸ hs0
  · refine Filter.frequently_atTop.2 fun N => ?_
    obtain ⟨n, hn, hss_n⟩ := hmem (N + 1) (u (N + 1)) (husl (N + 1))
    exact ⟨n, (hg.id_le (N + 1)).trans' (Nat.le_succ N) |>.trans hn, hss_n ▸ hu (N + 1)⟩

end InfiniteAccepts

end Cslib.SafraConstruction
