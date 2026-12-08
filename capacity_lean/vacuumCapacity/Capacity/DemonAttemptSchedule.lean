import Capacity.CouplingAttemptTimes
import Capacity.DemonEarlyRetry

/-! First-disagreement retries for the shared-stream two-demon coupling.
The schedule uses both full histories. Its stopping-time and resolved-failure
properties are proved here; uniform small error at good records is a premise. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

abbrev PairSample (d : ℕ) (E₁ E₂ Ω : Type*) :=
  ((E₁ × Record d) × (E₂ × Record d)) × (ℕ → Ω)

variable {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace E₁] [MeasurableSpace E₂]
  {config : Ω → Configuration d} {D₁ D₂ : Set (Space d)}

def pairDisagreement (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ s t : ℕ) :
    Set (PairSample d E₁ E₂ Ω) :=
  {p | samplePath config π₁ n₁ p.1.1 p.2 t - samplePath config π₁ n₁ p.1.1 p.2 s ≠
    samplePath config π₂ n₂ p.1.2 p.2 t - samplePath config π₂ n₂ p.1.2 p.2 s}

theorem pairDisagreement_measurable (hc : Measurable config)
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ)
    (default : Ω) (s t : ℕ) (hst : s ≤ t) :
    MeasurableSet[noiseFiltration t] (pairDisagreement config π₁ n₁ π₂ n₂ s t) := by
  have hnew := samplePair_endpoints_measurable_past hc π₁ hD₁ n₁ π₂ hD₂ n₂ default t
  have hold := (samplePair_endpoints_measurable_past hc π₁ hD₁ n₁ π₂ hD₂ n₂ default s).mono
    (noiseFiltration.mono hst) le_rfl
  let : MeasurableSpace (PairSample d E₁ E₂ Ω) := noiseFiltration t
  exact (measurableSet_eq_fun
    ((measurable_fst.comp hnew).sub (measurable_fst.comp hold))
    ((measurable_snd.comp hnew).sub (measurable_snd.comp hold))).compl

def pairCouplingAttemptTime (config : Ω → Configuration d)
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ : ℕ)
    (G : ℕ → Set (PairSample d E₁ E₂ Ω)) (start : PairSample d E₁ E₂ Ω → ℕ∞) :
    ℕ → PairSample d E₁ E₂ Ω → ℕ∞ :=
  couplingAttemptTime G (pairDisagreement config π₁ n₁ π₂ n₂) start

theorem pairCouplingAttemptTime_isStoppingTime (hc : Measurable config)
    (π₁ : Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ : ℕ) (default : Ω)
    (G : ℕ → Set (PairSample d E₁ E₂ Ω))
    (hG : ∀ t, MeasurableSet[noiseFiltration t] (G t))
    (start : PairSample d E₁ E₂ Ω → ℕ∞) (hstart : IsStoppingTime noiseFiltration start) (i : ℕ) :
    IsStoppingTime noiseFiltration (pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start i) :=
  isStoppingTime_couplingAttemptTime noiseFiltration G _ hG
    (fun s t hst => pairDisagreement_measurable hc π₁ hD₁ n₁ π₂ hD₂ n₂ default s t hst.le)
    start hstart i

omit [MeasurableSpace Ω] in
theorem pairCouplingAttemptTime_resolved
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ H : ℕ)
    (G : ℕ → Set (PairSample d E₁ E₂ Ω)) (start : PairSample d E₁ E₂ Ω → ℕ∞)
    (i j : ℕ) (hij : i < j) (p : PairSample d E₁ E₂ Ω) (s t : ℕ)
    (hs : pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start i p = s)
    (ht : pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start j p = t)
    (hf : p ∈ pairAttemptFailure config π₁ n₁ π₂ n₂ s H) :
    p ∈ pairAttemptFailureBefore config π₁ n₁ π₂ n₂ s H t := by
  obtain ⟨u, hsu, hut, hu, hmin⟩ := couplingAttemptTime_failure_witness G _ start p hij hs ht
  obtain ⟨k, hk, hne⟩ := hf
  have hpos : s < s + k := by
    cases k with
    | zero => simp only [Nat.add_zero, sub_self, ne_self_iff_false] at hne
    | succ k => omega
  have huk := hmin (s + k) hpos hne
  refine ⟨u - s, by omega, by omega, ?_⟩
  have heq : s + (u - s) = u := by omega
  simpa only [heq, pairDisagreement, mem_ofPred_eq] using hu

omit [MeasurableSpace Ω] in
theorem pairCouplingAttemptTime_agrees_before
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ : ℕ)
    (G : ℕ → Set (PairSample d E₁ E₂ Ω)) (start : PairSample d E₁ E₂ Ω → ℕ∞)
    (i : ℕ) (p : PairSample d E₁ E₂ Ω) (s t : ℕ)
    (hs : pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start i p = s) (hst : s ≤ t)
    (ht : (t : ℕ∞) < firstDisagreementTime (pairDisagreement config π₁ n₁ π₂ n₂)
      (pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start i) p) :
    samplePath config π₁ n₁ p.1.1 p.2 t - samplePath config π₁ n₁ p.1.1 p.2 s =
      samplePath config π₂ n₂ p.1.2 p.2 t - samplePath config π₂ n₂ p.1.2 p.2 s := by
  by_contra hne
  have hst' : s < t := by
    by_contra hn
    have heq : t = s := by omega
    simp [heq] at hne
  exact (not_le_of_gt ht) (firstDisagreementTime_le_of_mem _ _ p hs hst' hne)

omit [MeasurableSpace Ω] in
theorem pairCouplingAttemptTime_le_subset_failures
    (π₁ : Policy d D₁ E₁) (n₁ : ℕ) (π₂ : Policy d D₂ E₂) (n₂ T N : ℕ)
    (G : ℕ → Set (PairSample d E₁ E₂ Ω)) (start : PairSample d E₁ E₂ Ω → ℕ∞) :
    {p | pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start N p ≤ T} ⊆
      allAttemptsFailed (pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start)
        (fun s => pairAttemptFailure config π₁ n₁ π₂ n₂ s T) N := by
  intro p hp i hi
  have hN : pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start N p ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hp
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hN
  have hiN := couplingAttemptTime_mono G (pairDisagreement config π₁ n₁ π₂ n₂) start p hi.le
  have hI : pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start i p ≠ ⊤ :=
    ne_top_of_le_ne_top hN hiN
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hI
  obtain ⟨u, hsu, hut, hu, _⟩ := couplingAttemptTime_failure_witness G _ start p hi hs.symm ht.symm
  have htT : t ≤ T := by
    change pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start N p ≤ (T : ℕ∞) at hp
    rw [← ht] at hp
    exact WithTop.coe_le_coe.mp hp
  refine ⟨s, hs.symm, u - s, by omega, ?_⟩
  have heq : s + (u - s) = u := by omega
  simpa only [heq, pairDisagreement, mem_ofPred_eq] using hu

end Demon

theorem UnitPoissonCountLaw.demon_good_attempts_failure_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ H : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsProbabilityMeasure σ]
    (G : ℕ → Set (Demon.PairSample d E₁ E₂ Ω))
    (hG : ∀ t, MeasurableSet[noiseFiltration t] (G t))
    (start : Demon.PairSample d E₁ E₂ Ω → ℕ∞) (hstart : IsStoppingTime noiseFiltration start)
    (q : ℝ≥0∞)
    (hsmall : ∀ t p, p ∈ G t →
      Demon.pairFailureProbability μ config D₁ (n₁ + t) D₂ (n₂ + t) H
        (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t) ≤ q)
    (N : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
      (allAttemptsFailed (Demon.pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start)
        (fun t => Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ t H) N) ≤ q ^ N := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  apply hProcess.demon_early_retry_failure_le hc hd π₁ hD₁ n₁ π₂ hD₂ n₂ H σ
    (Demon.pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start)
    (fun i => Demon.pairCouplingAttemptTime_isStoppingTime hc π₁ hD₁ n₁ π₂ hD₂ n₂
      (Classical.ofNonempty : Ω) G hG start hstart i)
    (Demon.pairCouplingAttemptTime_resolved π₁ n₁ π₂ n₂ H G start) q
  intro i t p ht
  exact hsmall t p (couplingAttemptTime_good G _ start i p ht)

theorem UnitPoissonCountLaw.demon_attempt_count_le
    {d : ℕ} {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    {D₁ D₂ : Set (Space d)}
    (π₁ : Demon.Policy d D₁ E₁) (hD₁ : MeasurableSet D₁) (n₁ : ℕ)
    (π₂ : Demon.Policy d D₂ E₂) (hD₂ : MeasurableSet D₂) (n₂ T : ℕ)
    (σ : Measure ((E₁ × Demon.Record d) × (E₂ × Demon.Record d))) [IsProbabilityMeasure σ]
    (G : ℕ → Set (Demon.PairSample d E₁ E₂ Ω))
    (hG : ∀ t, MeasurableSet[noiseFiltration t] (G t))
    (start : Demon.PairSample d E₁ E₂ Ω → ℕ∞) (hstart : IsStoppingTime noiseFiltration start)
    (q : ℝ≥0∞)
    (hsmall : ∀ t p, t ≤ T → p ∈ G t →
      Demon.pairFailureProbability μ config D₁ (n₁ + t) D₂ (n₂ + t) T
        (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t) ≤ q)
    (N : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
      {p | Demon.pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start N p ≤ T} ≤ q ^ N := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let τ := Demon.pairCouplingAttemptTime config π₁ n₁ π₂ n₂ G start
  let τ' := fun i => censoredTime (τ i) T
  have hτ : ∀ i, IsStoppingTime noiseFiltration (τ' i) := fun i =>
    isStoppingTime_censoredTime noiseFiltration (τ i)
      (Demon.pairCouplingAttemptTime_isStoppingTime hc π₁ hD₁ n₁ π₂ hD₂ n₂
        (Classical.ofNonempty : Ω) G hG start hstart i) T
  have hresolved : ∀ i j, i < j → ∀ p (s t : ℕ), τ' i p = (s : ℕ∞) →
      τ' j p = (t : ℕ∞) → p ∈ Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ s T →
      p ∈ Demon.pairAttemptFailureBefore config π₁ n₁ π₂ n₂ s T t := by
    intro i j hij p s t hs ht hf
    exact Demon.pairCouplingAttemptTime_resolved π₁ n₁ π₂ n₂ T G start i j hij p s t
      ((censoredTime_eq_iff _ _ _ _).mp hs).1 ((censoredTime_eq_iff _ _ _ _).mp ht).1 hf
  have hq : ∀ i (t : ℕ) p, τ' i p = (t : ℕ∞) →
      Demon.pairFailureProbability μ config D₁ (n₁ + t) D₂ (n₂ + t) T
        (noiseRun (Demon.pairSearchSample config π₁ n₁ π₂ n₂) p.1 p.2 t) ≤ q := by
    intro i t p ht
    obtain ⟨ht, htT⟩ := (censoredTime_eq_iff _ _ _ _).mp ht
    exact hsmall t p htT (couplingAttemptTime_good G _ start i p ht)
  have hsub : {p | τ N p ≤ T} ⊆
      allAttemptsFailed τ' (fun t => Demon.pairAttemptFailure config π₁ n₁ π₂ n₂ t T) N := by
    intro p hp i hi
    obtain ⟨s, hs, hf⟩ := Demon.pairCouplingAttemptTime_le_subset_failures π₁ n₁ π₂ n₂ T N G start hp i hi
    change τ i p = (s : ℕ∞) at hs
    have hsT : s ≤ T := by
      have hle := (couplingAttemptTime_mono G (Demon.pairDisagreement config π₁ n₁ π₂ n₂)
        start p hi.le).trans hp
      change τ i p ≤ (T : ℕ∞) at hle
      rw [hs] at hle
      exact WithTop.coe_le_coe.mp hle
    exact ⟨s, (censoredTime_eq_iff _ _ _ _).mpr ⟨hs, hsT⟩, hf⟩
  exact (measure_mono hsub).trans
    (hProcess.demon_early_retry_failure_le hc hd π₁ hD₁ n₁ π₂ hD₂ n₂ T σ τ' hτ hresolved q hq N)

end Capacity
