import GeneralizedSorting.EmpiricalMajority
import GeneralizedSorting.SamplerProgram

/-! Actual zero-query pairwise predictions, with consistent reversal and
support at least 1/4 in the uniform compatible-order distribution. Only the
analysis enumerates the set of extensions; the program counts sample ranks.
-/

namespace GeneralizedSorting

open Finset
open scoped BigOperators

noncomputable def beforeEvent {N : ℕ} (Q : Finset (Fin N × Fin N))
    (e : Fin N × Fin N) : Finset (Extension Q) :=
  Finset.univ.filter (fun x => x.val e.1 < x.val e.2)

def pairMajority {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (e : Fin N × Fin N) : Bool :=
  decide (count ≤ 2 * (Finset.univ.filter
    (fun i => (samples i).val e.1 < (samples i).val e.2)).card)

theorem pairMajority_eq {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (e : Fin N × Fin N) :
    pairMajority samples e = empiricalMajority samples (beforeEvent Q e) := by
  simp [pairMajority, empiricalMajority, sampleVotes, beforeEvent]

abbrev PairPrediction (N : ℕ) := Fin N → Fin N → Bool

def predictsBefore {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (u v : Fin N) : Bool :=
  if u = v then false else if u < v then pairMajority samples (u, v)
    else !(pairMajority samples (v, u))

theorem predictsBefore_self {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (u : Fin N) : predictsBefore samples u u = false := by
  simp [predictsBefore]

theorem predictsBefore_reverse {N count : ℕ} {Q : Finset (Fin N × Fin N)}
    (samples : Fin count → Extension Q) (u v : Fin N) (hne : u ≠ v) :
    predictsBefore samples v u = !(predictsBefore samples u v) := by
  by_cases huv : u < v
  · have hvu : ¬v < u := by omega
    simp [predictsBefore, hne, Ne.symm hne, huv, hvu]
  · have hvu : v < u := by omega
    simp [predictsBefore, hne, Ne.symm hne, huv, hvu]

theorem beforeEvent_reverse {N : ℕ} (Q : Finset (Fin N × Fin N))
    (u v : Fin N) (hne : u ≠ v) : beforeEvent Q (v, u) = (beforeEvent Q (u, v))ᶜ := by
  ext x
  simp only [beforeEvent, mem_filter, mem_univ, true_and, mem_compl]
  have hh := x.val.injective.ne hne
  omega

def BalancedPrediction {N : ℕ} (Q : Finset (Fin N × Fin N)) [Nonempty (Extension Q)]
    (prediction : PairPrediction N) : Prop :=
  ∀ u v, u ≠ v → (1 / 4 : ℝ) ≤ eventProbability (PMF.uniformOfFintype (Extension Q))
    (if prediction u v then beforeEvent Q (u, v) else beforeEvent Q (v, u))

theorem predictsBefore_balanced {N count : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (p : PMF (Extension Q)) (hc : 0 < count)
    (samples : Fin count → Extension Q)
    (hs : samples ∉ simultaneousDeviation p (beforeEvent Q) count)
    (hp : ∀ e, |eventProbability p (beforeEvent Q e) -
      eventProbability (PMF.uniformOfFintype (Extension Q)) (beforeEvent Q e)| ≤ 1 / 8) :
    BalancedPrediction Q (predictsBefore samples) := by
  intro u v hne
  by_cases huv : u < v
  · have h := empiricalMajority_simultaneous_support p (PMF.uniformOfFintype (Extension Q))
      (beforeEvent Q) hc samples hs hp (u, v)
    rw [← pairMajority_eq, ← beforeEvent_reverse Q u v hne] at h
    simpa [predictsBefore, hne, huv] using h
  · have h := empiricalMajority_simultaneous_support p (PMF.uniformOfFintype (Extension Q))
      (beforeEvent Q) hc samples hs hp (v, u)
    rw [← pairMajority_eq, ← beforeEvent_reverse Q v u (Ne.symm hne)] at h
    cases hm : pairMajority samples (v, u) <;> simpa [predictsBefore, hne, huv, hm] using h

def predictionSampleCount (N confidence : ℕ) : ℕ := 64 * N ^ 2 * confidence

def balancedPredictionProgram {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (confidence : ℕ) : BitProgram (PairPrediction N) :=
  (sampleVectorProgram (extensionSamplerProgram Q hn 16) (predictionSampleCount N confidence)).map
    predictsBefore

noncomputable def predictionFailure {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] : Finset (PairPrediction N) := by
  classical
  exact Finset.univ.filter (fun prediction => ¬BalancedPrediction Q prediction)

theorem balancedPredictionProgram_failure {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (confidence : ℕ) (hc : 0 < confidence) :
    eventProbability (balancedPredictionProgram Q hn confidence).law (predictionFailure Q) ≤
      (confidence : ℝ)⁻¹ := by
  classical
  have hn0 : 0 < N := by omega
  have hnR : (0 : ℝ) < N := by exact_mod_cast hn0
  have hcR : (0 : ℝ) < confidence := by exact_mod_cast hc
  have hcount : 0 < predictionSampleCount N confidence := by
    unfold predictionSampleCount
    positivity
  let p := (extensionSamplerProgram Q hn 16).law
  have hp : ∀ e, |eventProbability p (beforeEvent Q e) -
      eventProbability (PMF.uniformOfFintype (Extension Q)) (beforeEvent Q e)| ≤ 1 / 8 := by
    intro e
    have h := extensionSamplerProgram_event_bound Q hn 16 (by decide) (beforeEvent Q e)
    norm_num at h
    exact h
  have hmono : eventProbability (balancedPredictionProgram Q hn confidence).law (predictionFailure Q) ≤
      eventProbability (sampleVector p (predictionSampleCount N confidence))
        (simultaneousDeviation p (beforeEvent Q) (predictionSampleCount N confidence)) := by
    rw [balancedPredictionProgram, BitProgram.law_map, sampleVectorProgram_law,
      eventProbability, finiteExpect_map]
    apply finiteExpect_mono
    intro samples
    by_cases hs : samples ∈ simultaneousDeviation p (beforeEvent Q) (predictionSampleCount N confidence)
    · simp only [hs, if_true]
      split_ifs <;> norm_num
    · have hg := predictsBefore_balanced Q p hcount samples hs hp
      simp [hs, predictionFailure, hg]
  apply hmono.trans
  have h := simultaneousDeviation_bound p (beforeEvent Q) (predictionSampleCount N confidence) hcount
  calc
    _ ≤ 64 * (Fintype.card (Fin N × Fin N) : ℝ) / predictionSampleCount N confidence := h
    _ = _ := by
      simp only [Fintype.card_prod, Fintype.card_fin, predictionSampleCount,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      field_simp

theorem balancedPredictionProgram_bits {N : ℕ} (Q : Finset (Fin N × Fin N))
    [Nonempty (Extension Q)] (hn : 2 ≤ N) (confidence : ℕ) :
    (balancedPredictionProgram Q hn confidence).bitCount ≤ 1048576 * confidence * N ^ 15 := by
  apply ((sampleVectorProgram _ _).map_bits_le _).trans
  apply (sampleVectorProgram_bits _ _).trans
  apply (Nat.mul_le_mul_left _ (extensionSamplerProgram_bits Q hn 16)).trans_eq
  simp only [predictionSampleCount]
  ring

end GeneralizedSorting
