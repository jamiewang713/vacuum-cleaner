import Capacity.DemonMarkedExploration
import Capacity.MultiplicativeMaximal

/-! One all-time regional-volume event for the actual demon. The result
counts discoveries in the target, not elapsed exterior time. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity
namespace Demon

variable {d : ℕ} {Ω E : Type*} [MeasurableSpace E] {D : Set (Space d)}

def accumulatedRegionalVolume (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (M : Set (Space d)) : ℕ → E × Ω → ℝ
  | 0, _ => 0
  | n + 1, p => accumulatedRegionalVolume config π start M n p +
      regionalFreshVolume π M n (observation config π start n p)
        (path (config p.2).1 π p.1 start (n + 1))

def regionalDiscoveryCount (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (M : Set (Space d)) : ℕ → E × Ω → ℕ
  | 0, _ => 0
  | n + 1, p => regionalDiscoveryCount config π start M n p +
      if path (config p.2).1 π p.1 start (n + 1) ∈ M then 1 else 0

def regionalStepFactor (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (M : Set (Space d)) (n : ℕ) (p : E × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (regionalStepTilt π M n (observation config π start n p)
    (path (config p.2).1 π p.1 start (n + 1)))

theorem regionalStepFactor_measurable_next (config : Ω → Configuration d)
    (π : Policy d D E) (hD : MeasurableSet D) (start : Space d)
    {M : Set (Space d)} (hM : MeasurableSet M) (n : ℕ) :
    Measurable[processInformation config π start (n + 1)]
      (regionalStepFactor config π start M n) := by
  have ho : Measurable[processInformation config π start (n + 1)]
      (observation config π start n) :=
    (comap_measurable _).mono (processInformation_mono config π start (Nat.le_succ n)) le_rfl
  have hz : Measurable[processInformation config π start (n + 1)]
      (fun p : E × Ω => path (config p.2).1 π p.1 start (n + 1)) := by
    have hev : Measurable (fun o : E × Record d => o.2.2 (n + 1)) := by fun_prop
    have hm := hev.comp (comap_measurable (observation config π start (n + 1)))
    simpa only [Function.comp_def, observation, observedRecord, observed_endpoint, path] using hm
  exact ((measurable_regionalStepTilt π hD hM n).comp (ho.prodMk hz)).ennreal_ofReal

theorem regional_factorProduct_eq (config : Ω → Configuration d) (π : Policy d D E)
    (start : Space d) (M : Set (Space d)) (N : ℕ) (p : E × Ω) :
    factorProduct (regionalStepFactor config π start M) N p =
      ENNReal.ofReal (Real.exp (accumulatedRegionalVolume config π start M N p / 2 -
        Real.log 2 * regionalDiscoveryCount config π start M N p)) := by
  induction N with
  | zero => simp [factorProduct, accumulatedRegionalVolume, regionalDiscoveryCount]
  | succ N ih =>
    have ht (n : ℕ) : regionalStepFactor config π start M n p =
        ENNReal.ofReal (Real.exp
          (regionalFreshVolume π M n (observation config π start n p)
            (path (config p.2).1 π p.1 start (n + 1)) / 2 -
            Real.log 2 * (if path (config p.2).1 π p.1 start (n + 1) ∈ M then 1 else 0))) := by
      unfold regionalStepFactor regionalStepTilt
      split_ifs <;> simp [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
    rw [factorProduct, ih, ht, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [accumulatedRegionalVolume, regionalDiscoveryCount, Nat.cast_add]
    split_ifs <;> push_cast <;> ring

end Demon

/-- Regional explored volume cannot greatly exceed the number of regional
discoveries, simultaneously at every finite time. This includes arbitrary
exterior searches and permits an infinite spending time. -/
theorem UnitPoissonCountLaw.demon_regional_volume_excess_tail
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) {M : Set (Space d)} (hM : MeasurableSet M) (u : ℝ) :
    (ν.prod μ) {p | ∃ N : ℕ,
      2 * Real.log 2 * Demon.regionalDiscoveryCount config π start M N p + 2 * u ≤
        Demon.accumulatedRegionalVolume config π start M N p} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let f : Filtration ℕ (inferInstance : MeasurableSpace (E × Ω)) :=
    { seq := Demon.processInformation config π start
      mono' := Demon.processInformation_mono config π start
      le' := fun n => (Demon.measurable_observation hc π hD start n).comap_le }
  let F := Demon.regionalStepFactor config π start M
  have hF (n : ℕ) : Measurable[f (n + 1)] (F n) :=
    Demon.regionalStepFactor_measurable_next config π hD start hM n
  have hb (n : ℕ) (B : Set (E × Ω)) (hB : MeasurableSet[f n] B) :
      ∫⁻ p in B, F n p ∂ν.prod μ ≤ (ν.prod μ) B :=
    hProcess.demon_conditional_marked_exponential hc hd ν π hD start hM n hB
  have htail := factorProduct_maximal_bound (ν.prod μ) f F hF hb
    (c := ENNReal.ofReal (Real.exp u)) (by positivity) ENNReal.ofReal_ne_top
  calc
    _ ≤ (ν.prod μ) {p | ∃ N, ENNReal.ofReal (Real.exp u) ≤ factorProduct F N p} := by
      apply measure_mono
      rintro p ⟨N, hN⟩
      refine ⟨N, ?_⟩
      rw [Demon.regional_factorProduct_eq]
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / ENNReal.ofReal (Real.exp u) := htail
    _ = _ := by rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos u), one_div]

end Capacity
