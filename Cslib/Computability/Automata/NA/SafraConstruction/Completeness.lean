/-
Copyright (c) 2026 Ching-Tsun Chou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou
-/

module

public import Cslib.Computability.Automata.NA.SafraConstruction.SafraSpec


/-! # Completeness of the Safra construction

Assuming that a nondeterministic Büchi automaton `na` and a deterministic Rabin automaton `mda`
satisfy `SafraSpec`, we prove in this file that if a run of `na` is accepting, then the
corresponding run of `mda` is also accepting.  (We may speak of "*the* corresponding run" because
`mda` is deterministic.)  The proof is a formalization of the "only if" direction of the proof
of Proposition 1 of [Schewe2009].
-/

@[expose] public section

namespace Cslib.SafraConstruction.SafraSpec

open Descriptive List Set Filter Automata ωAcceptor

variable {State Symbol : Type*}
  {na : NA.Buchi State Symbol} {mda : DA.Rabin (MacroState State) Symbol}
  {as : ωSequence Symbol} {ss : ωSequence State}

/-- Every macro-state in a run of the Rabin automaton is well-formed. -/
theorem macro_state_wellFormed (hs : SafraSpec na mda) (as : ωSequence Symbol) (n : ℕ) :
    (mda.run as n).WellFormed := by
  cases n with
  | zero => exact hs.start_wellFormed
  | succ n => rw [DA.run_succ]; exact hs.tr_wellFormed _ _

/-- Every state in a run of the Büchi automaton is a member of the corresponding macro-state. -/
theorem state_mem_macro_states (hs : SafraSpec na mda) (hr : na.Run as ss) (n : ℕ) :
    ss n ∈ ((mda.run as) n).states := by
  induction n with
  | zero => simpa [hs.start_states] using hr.start
  | succ n ih =>
    rw [DA.run_succ, hs.tr_states]
    exact Set.mem_biUnion ih (hr.trans n)

/-- The host of a state in a run of the Büchi automaton. -/
def runHost (hs : SafraSpec na mda) (hr : na.Run as ss) (k : ℕ) : List ℕ :=
  (mda.run as k).host ⟨ss k, hs.state_mem_macro_states hr k⟩

/-- In a run of the Büchi automaton, the hosts of two successive states share prefixes
up to the smaller of the two's lengths. -/
theorem runHost_take_succ_le (hs : SafraSpec na mda) (hr : na.Run as ss) {l n : ℕ}
    (hl : l ≤ (hs.runHost hr n).length) (hl' : l ≤ (hs.runHost hr (n + 1)).length) :
    (hs.runHost hr (n + 1)).take l ≤ (hs.runHost hr n).take l := by
  obtain ⟨h1, -⟩ := hs.tr_forward (mda.run as n) (as n)
    (hs.state_mem_macro_states hr n) (hs.state_mem_macro_states hr (n + 1)) (hr.trans n)
  rcases h1 with ⟨hdl, -⟩ | ⟨hp, -⟩
  · exact take_le_take_of_deepLeft hl hdl
  · exact (take_eq_of_prefix hp hl').symm.le

/-- In a run of the Büchi automaton, there is a bound on the lengths of paths in the Safra tree
and a bound on the elements in those paths. -/
theorem host_mem_boundedLists [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) (k : ℕ) :
    hs.runHost hr k ∈ boundedLists (Nat.card State + 1) (Nat.card State + 1) :=
  (mda.run as k).mem_boundedLists (hs.macro_state_wellFormed as k)
    ((mda.run as k).host_mem_safraTree ⟨ss k, hs.state_mem_macro_states hr k⟩)

/-- The set of hosts that occur infinitely often in a run of the Büchi automaton. -/
def freqHosts (hs : SafraSpec na mda) (hr : na.Run as ss) : Set (List ℕ) :=
  {x | ∃ᶠ k in atTop, hs.runHost hr k = x}

/-- In a run of the Büchi automaton, eventually all hosts occur infinitely oftem. -/
theorem eventually_mem_freqHosts [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) :
    ∀ᶠ k in atTop, hs.runHost hr k ∈ hs.freqHosts hr := by
  set S := boundedLists (Nat.card State + 1) (Nat.card State + 1)
  have hall : ∀ x ∈ S \ hs.freqHosts hr, ∀ᶠ k in atTop, hs.runHost hr k ≠ x :=
    fun x hx => by simpa [freqHosts, Filter.not_frequently] using hx.2
  filter_upwards [((boundedLists_finite _ _).sdiff).eventually_all.2 hall] with k hk
  by_contra hn
  exact hk (hs.runHost hr k) ⟨hs.host_mem_boundedLists hr k, hn⟩ rfl

/-- In a run of the Büchi automaton, there is at least one host that occurs infinitely oftem. -/
theorem freqHosts_nonempty [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) :
    (hs.freqHosts hr).Nonempty :=
  (hs.eventually_mem_freqHosts hr).exists.elim fun _ hk ↦ ⟨_, hk⟩

open Classical in
/-- The shortest length of the hosts that occur infinitely often in a run of the Büchi automaton -/
noncomputable def shortestHostLen [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) : ℕ :=
  Nat.find (p := fun n => ∃ x ∈ hs.freqHosts hr, x.length = n) <| by
    obtain ⟨x, hx⟩ := hs.freqHosts_nonempty hr
    exact ⟨x.length, x, hx, rfl⟩

/-- Existence of infinitely many positions at which the shortest host length are achieved. -/
theorem shortestHostLen_infinitely [Finite State]
    (hs : SafraSpec na mda) (hr : na.Run as ss) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ k, (hs.runHost hr (f 0 + k)).length ≥ hs.shortestHostLen hr) ∧
      (∀ i, (hs.runHost hr (f i)).length = hs.shortestHostLen hr) := by
  classical
  obtain ⟨x, hx, hlen⟩ := Nat.find_spec (p := fun n => ∃ x ∈ hs.freqHosts hr, x.length = n) <| by
    obtain ⟨x, hx⟩ := hs.freqHosts_nonempty hr
    exact ⟨x.length, x, hx, rfl⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hs.eventually_mem_freqHosts hr)
  have hfreq : ∃ᶠ k in atTop, hs.runHost hr k = x ∧ n ≤ k :=
    Frequently.and_eventually hx (eventually_ge_atTop n)
  obtain ⟨f, hmono, hf⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨f, hmono, fun k => Nat.find_min' _ ⟨_, hn _ ?_, rfl⟩, fun i => ?_⟩
  · exact (hf 0).2.trans (Nat.le_add_right _ k)
  · rw [(hf i).1]
    exact hlen

/-- `shortestHostPos` is the infinite sequence of positions in a run of the Büchi automaton
where the hosts have the shortest length. -/
noncomputable def shortestHostPos [Finite State]
    (hs : SafraSpec na mda) (hr : na.Run as ss) : ℕ → ℕ :=
  Classical.choose (hs.shortestHostLen_infinitely hr)

/-- The property characterizing `shortestHostPos`. -/
theorem shortestHostPos_spec [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) :
    StrictMono (hs.shortestHostPos hr) ∧
      (∀ k, (hs.runHost hr (hs.shortestHostPos hr 0 + k)).length ≥ hs.shortestHostLen hr) ∧
      (∀ i, (hs.runHost hr (hs.shortestHostPos hr i)).length = hs.shortestHostLen hr) :=
  Classical.choose_spec (hs.shortestHostLen_infinitely hr)

/-- `shortestHostVal` is the infinite sequence of hosts at the positions `shortestHostPos`. -/
noncomputable def shortestHostVal [Finite State]
    (hs : SafraSpec na mda) (hr : na.Run as ss) : ℕ → List ℕ :=
  hs.runHost hr ∘ hs.shortestHostPos hr

/-- At all positions at or beyond `shortestHostPos 0` in a run of the Büchi automaton,
the hosts have lengths at least `shortestHostLen`. -/
theorem shortestHostLen_le_length [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss)
    {n : ℕ} (hn : hs.shortestHostPos hr 0 ≤ n) :
    hs.shortestHostLen hr ≤ (hs.runHost hr n).length := by
  have := (hs.shortestHostPos_spec hr).2.1 (n - hs.shortestHostPos hr 0)
  rwa [Nat.add_sub_cancel' hn] at this

/-- From `shortestHostPos 0` on, the prefixes of length `shortestHostLen` of the hosts
are antitone a run of the Büchi automaton,. -/
theorem host_take_antitone [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss)
    {n m : ℕ} (hn : hs.shortestHostPos hr 0 ≤ n) (hnm : n ≤ m) :
    (hs.runHost hr m).take (hs.shortestHostLen hr) ≤
      (hs.runHost hr n).take (hs.shortestHostLen hr) := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
    exact (hs.runHost_take_succ_le hr (hs.shortestHostLen_le_length hr (hn.trans hnm))
      (hs.shortestHostLen_le_length hr (hn.trans (hnm.trans (Nat.le_succ _))))).trans ih

/-- `shortestHostVal` is an antitone sequence with respect to the lexicographic order. -/
theorem shortestHostVal_antitone [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) :
    Antitone (hs.shortestHostVal hr) := by
  obtain ⟨hmono, -, heq⟩ := hs.shortestHostPos_spec hr
  intro i j hij
  have h := hs.host_take_antitone hr (hmono.monotone (Nat.zero_le i)) (hmono.monotone hij)
  rwa [take_of_length_le (heq i).le, take_of_length_le (heq j).le] at h

/-- Eventually `shortestHostVal` stabilizes to a single path. -/
theorem shortestHostVal_eventually_stable [Finite State]
    (hs : SafraSpec na mda) (hr : na.Run as ss) :
    ∃ x n, ∀ k, hs.shortestHostVal hr (n + k) = x := by
  have hfin : (range (hs.shortestHostVal hr)).Finite :=
    (boundedLists_finite _ _).subset <| by
      rintro _ ⟨i, rfl⟩
      exact hs.host_mem_boundedLists hr _
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ :=
    exists_min_image (range (hs.shortestHostVal hr)) id hfin (range_nonempty _)
  refine ⟨hs.shortestHostVal hr n, n, fun k => ?_⟩
  exact le_antisymm (hs.shortestHostVal_antitone hr (Nat.le_add_right n k)) (hmin _ ⟨n + k, rfl⟩)

/-- The path to which `shortestHostVal` stabilizes. -/
noncomputable def stableHost [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) : List ℕ :=
  Classical.choose (hs.shortestHostVal_eventually_stable hr)

/-- The starting index in the sequence `shortestHostVal` from which onward `shortestHostVal`
stabilizes. -/
noncomputable def stableHostStartIdx [Finite State]
    (hs : SafraSpec na mda) (hr : na.Run as ss) : ℕ :=
  Classical.choose (Classical.choose_spec (hs.shortestHostVal_eventually_stable hr))

/-- The starting position in a run of the Büchi automaton from which onward `shortestHostVal`
stabilizes. -/
noncomputable def stableHostStartPos [Finite State]
    (hs : SafraSpec na mda) (hr : na.Run as ss) : ℕ :=
  hs.shortestHostPos hr (hs.stableHostStartIdx hr)

/-- The property characterizing `stableHost` and `stableHostStartIdx`. -/
theorem stableHost_spec [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) (k : ℕ) :
    hs.shortestHostVal hr (hs.stableHostStartIdx hr + k) = hs.stableHost hr :=
  Classical.choose_spec (Classical.choose_spec (hs.shortestHostVal_eventually_stable hr)) k

/-- At all indexes at or beyond `stableHostStartIdx` in the sequence `shortestHostPos`,
the hosts equal `stableHost`. -/
theorem host_shortestHostPos_eq_stableHost [Finite State] (hs : SafraSpec na mda)
    (hr : na.Run as ss) {j : ℕ} (hj : hs.stableHostStartIdx hr ≤ j) :
    hs.runHost hr (hs.shortestHostPos hr j) = hs.stableHost hr := by
  have := hs.stableHost_spec hr (j - hs.stableHostStartIdx hr)
  rwa [Nat.add_sub_cancel' hj] at this

/-- At all positions at or beyond `stableHostStartPos` in a run of the Büchi automaton,
the prefixes of length `shortestHostLen` of all hosts equal `stableHost`. -/
theorem host_take_eq_stableHost [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss)
    {n : ℕ} (hn : hs.stableHostStartPos hr ≤ n) :
    (hs.runHost hr n).take (hs.shortestHostLen hr) = hs.stableHost hr := by
  obtain ⟨hmono, -, heq⟩ := hs.shortestHostPos_spec hr
  set f := hs.shortestHostPos hr
  set n0 := hs.stableHostStartIdx hr
  have htake : ∀ k, (hs.runHost hr (f (n0 + k))).take (hs.shortestHostLen hr) = hs.stableHost hr :=
    fun k => by
      rw [List.take_of_length_le (heq _).le]
      exact hs.stableHost_spec hr k
  have hf0 : f 0 ≤ f n0 := hmono.monotone (Nat.zero_le _)
  apply le_antisymm
  · have h := hs.host_take_antitone hr hf0 hn
    rwa [← Nat.add_zero n0, htake 0] at h
  · have hle : n ≤ f (n0 + n) := (Nat.le_add_left n n0).trans (hmono.id_le _)
    have h := hs.host_take_antitone hr (hf0.trans hn) hle
    rwa [htake n] at h

/-- At all positions at or beyond `stableHostStartPos` in a run of the Büchi automaton,
`stableHost` is the prefix of all hosts. -/
theorem stableHost_prefix_host [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss)
    {n : ℕ} (hn : hs.stableHostStartPos hr ≤ n) :
    hs.stableHost hr <+: hs.runHost hr n := by
  rw [← hs.host_take_eq_stableHost hr hn]
  exact List.take_prefix _ _

/-- At all positions beyond `stableHostStartPos` in a run of the Büchi automaton,
`stableHost` is always in the stable tree of the Rabin automaton. -/
theorem stableHost_stable [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss) (k : ℕ) :
    hs.stableHost hr ∈ (mda.run as (hs.stableHostStartPos hr + k + 1)).stableTree := by
  set n := hs.stableHostStartPos hr
  have hn : n ≤ n + k := Nat.le_add_right n k
  obtain ⟨-, h2⟩ := hs.tr_forward (mda.run as (n + k)) (as (n + k))
    (hs.state_mem_macro_states hr (n + k)) (hs.state_mem_macro_states hr (n + k + 1))
    (hr.trans _)
  exact h2 _ (hs.stableHost_prefix_host hr hn)
    (hs.stableHost_prefix_host hr (hn.trans (Nat.le_succ _)))

/-- At all position `n` at or beyond `stableHostStartPos` in a run of the Büchi automaton,
if `stableHost` is not accepting but the host equals `stableHast` at time `n + 1`,
then the host equals `stableHast` at time `n` already. -/
theorem host_eq_stableHost_of_succ [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss)
    {n : ℕ} (hn : hs.stableHostStartPos hr ≤ n)
    (hna : ¬ hs.stableHost hr ∈ (mda.run as (n + 1)).accept)
    (h : hs.runHost hr (n + 1) = hs.stableHost hr) : hs.runHost hr n = hs.stableHost hr := by
  obtain ⟨h1, -⟩ := hs.tr_forward (mda.run as n) (as n)
    (hs.state_mem_macro_states hr n) (hs.state_mem_macro_states hr (n + 1)) (hr.trans n)
  have hp := hs.stableHost_prefix_host hr hn
  rcases h1 with ⟨hdl, -⟩ | ⟨-, ha⟩
  · change DeepLeft (hs.runHost hr (n + 1)) (hs.runHost hr n) at hdl
    rw [h] at hdl
    rcases hdl with hp' | ⟨-, hnp⟩
    · exact (hp.eq_of_length_le hp'.length_le).symm
    · exact absurd hp hnp
  · change hs.runHost hr (n + 1) ∈ (mda.run as (n + 1)).accept at ha
    rw [h] at ha
    exact absurd ha hna

/-- If `stableHost` is not infinitely often accepting, then the host is eventually always
equal to `stableHost`. -/
theorem host_eventually_eq_stableHost [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss)
    (hna : ¬ ∃ᶠ k in atTop, hs.stableHost hr ∈ (mda.run as k).accept) :
    ∃ k, ∀ n, hs.shortestHostPos hr k ≤ n → hs.runHost hr n = hs.stableHost hr := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hna)
  obtain ⟨hmono, -, -⟩ := hs.shortestHostPos_spec hr
  set f := hs.shortestHostPos hr
  set n0 := hs.stableHostStartIdx hr
  refine ⟨n0 + N, fun n hn => ?_⟩
  have hT : f n0 ≤ f (n0 + N) := hmono.monotone (Nat.le_add_right _ _)
  have hNle : N ≤ f (n0 + N) := (Nat.le_add_left N n0).trans (hmono.id_le _)
  -- backward induction: if the host is `stableHost` at time `m + d`, it is so at time `m`
  have key : ∀ d m, f (n0 + N) ≤ m →
      hs.runHost hr (m + d) = hs.stableHost hr → hs.runHost hr m = hs.stableHost hr := by
    intro d
    induction d with
    | zero => intro m _ h; exact h
    | succ d ih =>
      intro m hm h
      have h1 : hs.runHost hr (m + 1) = hs.stableHost hr :=
        ih (m + 1) (hm.trans (Nat.le_succ m)) (by rwa [Nat.add_right_comm, Nat.add_assoc])
      exact hs.host_eq_stableHost_of_succ hr (hT.trans hm)
        (hN _ (hNle.trans (hm.trans (Nat.le_succ m)))) h1
  have hm : n ≤ f (n0 + n) := (Nat.le_add_left n n0).trans (hmono.id_le _)
  refine key (f (n0 + n) - n) n hn ?_
  rw [Nat.add_sub_cancel' hm]
  exact hs.host_shortestHostPos_eq_stableHost hr (Nat.le_add_right _ _)

/-- If a run of the Büchi automaton is infinitely often accepting, then `stableHost` is
infinitely often accepting in the corresponding run of the Rabin automaton. -/
theorem stableHost_accept_frequently [Finite State] (hs : SafraSpec na mda) (hr : na.Run as ss)
    (ha : ∃ᶠ k in atTop, ss k ∈ na.accept) :
    ∃ᶠ k in atTop, hs.stableHost hr ∈ (mda.run as k).accept := by
  by_contra hna
  obtain ⟨k, hk⟩ := hs.host_eventually_eq_stableHost hr hna
  set p := hs.shortestHostPos hr k
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hna)
  obtain ⟨n, hn, hfin⟩ := frequently_atTop.1 ha (p + N + 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hm : hs.runHost hr m = hs.stableHost hr := hk m (by lia)
  have hm' : hs.runHost hr (m + 1) = hs.stableHost hr := hk (m + 1) (by lia)
  obtain ⟨h1, -⟩ := hs.tr_forward (mda.run as m) (as m)
    (hs.state_mem_macro_states hr m) (hs.state_mem_macro_states hr (m + 1)) (hr.trans m)
  rcases h1 with ⟨-, hne⟩ | ⟨-, ha'⟩
  · have hne' : hs.runHost hr (m + 1) ≠ hs.runHost hr m := hne hfin
    exact hne' (hm'.trans hm.symm)
  · change hs.runHost hr (m + 1) ∈ (mda.run as (m + 1)).accept at ha'
    rw [hm'] at ha'
    exact hN (m + 1) (by lia) ha'

/-- An ω-word is accepted by the Büchi automaton `na`, then it is also accepted by the
Rabin automaton `mda`, provided that `na` and `mda` satisfy `SafraSpec`. -/
theorem safraSpec_complete [Finite State] (hs : SafraSpec na mda)
    (h : Accepts na as) : Accepts mda as := by
  obtain ⟨ss, hr, ha⟩ := h
  refine ⟨({ms | hs.stableHost hr ∈ ms.accept}, {ms | hs.stableHost hr ∉ ms.stableTree}),
    by rw [hs.pairs]; exact ⟨hs.stableHost hr, rfl⟩, ?_, ?_⟩
  · exact hs.stableHost_accept_frequently hr ha
  · refine eventually_atTop.2 ⟨hs.stableHostStartPos hr + 1, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_right_comm]
    simpa using hs.stableHost_stable hr j

end Cslib.SafraConstruction.SafraSpec
