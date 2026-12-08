import Capacity.DemonSearchTail
import Capacity.DemonFiltration
import Capacity.RareTrialMaximal

/-! Frequency of long searches in the actual demon process. The entire
swept history enters the fresh-volume test. A fixed-radius cap over the
whole history is not needed, and exterior relocations are not search radii. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity
namespace Demon

variable {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
  {D : Set (Space d)}

theorem processInformation_mono (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) : Monotone (processInformation config π start) := by
  intro n m hnm
  let g := fun o : E × Record d => (o.1, observed n o.2)
  have hg : Measurable g := measurable_fst.prodMk ((measurable_observed n).comp measurable_snd)
  have heq : observation config π start n = g ∘ observation config π start m := by
    funext p
    simp only [g, observation, observedRecord, Function.comp_apply, observed_nested hnm,
      observed_record_le _ π _ _ hnm]
  change MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

def searchWindowFiltration [MeasurableSpace Ω] {config : Ω → Configuration d} (hc : Measurable config)
    (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) (b : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (E × Ω)) where
  seq n := processInformation config π start (b + n)
  mono' _ _ h := processInformation_mono config π start (Nat.add_le_add_left h b)
  le' n := (measurable_observation hc π hD start (b + n)).comap_le

theorem searchRadius_measurable_next (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (n : ℕ) :
    Measurable[processInformation config π start (n + 1)] (searchRadius config π start n) := by
  let F := fun o : E × Record d => dist (o.2.1 n) (o.2.2 (n + 1))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have heq : searchRadius config π start n = F ∘ observation config π start (n + 1) := by
    funext p
    simp only [F, Function.comp_apply, observation, observedRecord, observed,
      if_pos (Nat.lt_succ_self n), min_self, record_succ_center, searchRadius, path]
  rw [heq]
  exact hF.comp (comap_measurable (observation config π start (n + 1)))

def freshLongSearch (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (ρ a : ℝ) (n : ℕ) : Set (E × Ω) :=
  {p | a ≤ freshSearchVolume π n ρ (observation config π start n p) ∧
    ρ ≤ searchRadius config π start n p}

theorem freshSearchVolume_measurable_past (config : Ω → Configuration d)
    (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) (n : ℕ) (ρ : ℝ) :
    Measurable[processInformation config π start n]
      (fun p => freshSearchVolume π n ρ (observation config π start n p)) :=
  (measurable_freshSearchVolume π hD n ρ).comp (comap_measurable (observation config π start n))

theorem freshLongSearch_measurable_next (config : Ω → Configuration d)
    (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) (ρ a : ℝ) (n : ℕ) :
    MeasurableSet[processInformation config π start (n + 1)] (freshLongSearch config π start ρ a n) :=
  ((processInformation_mono config π start (Nat.le_succ n)) _
    (measurableSet_le measurable_const (freshSearchVolume_measurable_past config π hD start n ρ))).inter
      (measurableSet_le measurable_const (searchRadius_measurable_next config π start n))

end Demon

theorem UnitPoissonCountLaw.demon_fresh_long_search_past_le
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν] {D : Set (Space d)}
    (π : Demon.Policy d D E) (hD : MeasurableSet D) (start : Space d) (n : ℕ) (ρ a : ℝ)
    {B : Set (E × Ω)} (hB : MeasurableSet[Demon.processInformation config π start n] B) :
    (ν.prod μ) (B ∩ Demon.freshLongSearch config π start ρ a n) ≤
      ENNReal.ofReal (Real.exp (-a)) * (ν.prod μ) B := by
  let A : Set (E × Ω) := {p | a ≤ Demon.freshSearchVolume π n ρ (Demon.observation config π start n p)}
  have hA : MeasurableSet[Demon.processInformation config π start n] A :=
    measurableSet_le measurable_const (Demon.freshSearchVolume_measurable_past config π hD start n ρ)
  have h := hProcess.demon_search_tail_past_le hc hd ν π hD start n ρ a (hB.inter hA)
    (fun _ hp => hp.2)
  have heq : B ∩ Demon.freshLongSearch config π start ρ a n =
      (B ∩ A) ∩ {p | ρ ≤ Demon.searchRadius config π start n p} := by
    ext p
    simp only [Demon.freshLongSearch, A, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [heq]
  exact h.trans ((mul_le_mul' (measure_mono inter_subset_left) le_rfl).trans_eq (mul_comm _ _))

/-- Simultaneously for every length, fresh-volume long searches have at most
a linear count plus an exponential-tail overshoot. The start time is arbitrary. -/
theorem UnitPoissonCountLaw.demon_fresh_long_search_count_maximal
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν] {D : Set (Space d)}
    (π : Demon.Policy d D E) (hD : MeasurableSet D) (start : Space d) (b : ℕ) (ρ a u : ℝ) :
    (ν.prod μ) {p | ∃ L : ℕ,
      u ≤ a * activeTrialCount (fun i => Demon.freshLongSearch config π start ρ a (b + i)) L p -
        (L : ℝ) * Real.log 2} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  exact rare_trial_count_maximal (ν.prod μ) (Demon.searchWindowFiltration hc π hD start b) _
    (fun i => by
      change MeasurableSet[Demon.processInformation config π start (b + (i + 1))] _
      simpa only [Nat.add_assoc] using
        Demon.freshLongSearch_measurable_next config π hD start ρ a (b + i)) a u
    (fun i B hB => hProcess.demon_fresh_long_search_past_le hc hd ν π hD start (b + i) ρ a hB)

theorem UnitPoissonCountLaw.demon_fresh_long_search_count_tail
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν] {D : Set (Space d)}
    (π : Demon.Policy d D E) (hD : MeasurableSet D) (start : Space d) (b L k : ℕ)
    (ρ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (ν.prod μ) {p | k ≤ activeTrialCount
      (fun i => Demon.freshLongSearch config π start ρ a (b + i)) L p} ≤
        ENNReal.ofReal (Real.exp ((L : ℝ) * Real.log 2 - a * k)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  exact rare_trial_count_tail (ν.prod μ) (Demon.searchWindowFiltration hc π hD start b) _
    (fun i => by
      change MeasurableSet[Demon.processInformation config π start (b + (i + 1))] _
      simpa only [Nat.add_assoc] using
        Demon.freshLongSearch_measurable_next config π hD start ρ a (b + i)) ha
    (fun i B hB => hProcess.demon_fresh_long_search_past_le hc hd ν π hD start (b + i) ρ a hB) L k

end Capacity
