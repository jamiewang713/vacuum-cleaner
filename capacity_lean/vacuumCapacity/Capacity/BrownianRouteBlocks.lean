import Capacity.BrownianEuclideanBlocks
import Capacity.BrownianInitialPush
import Capacity.BrownianConfinementLower

/-! Joint probability of the three deterministic Brownian route blocks.
All block probabilities and their independence are derived; only explicit
numerical geometry and standard Brownian data occur in the theorem. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

def euclideanAccessEvent {d : ℕ} {Ω : Type*} (U : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (start center target : EuclideanSpace ℝ (Fin d)) (ρ w : ℝ) (N : ℕ) : Set Ω :=
  {ω | (∀ i, |(start + σ • U N ω - target) i| ≤ w) ∧
    ∀ n : ℕ, n ≤ N → ρ < ‖start + σ • U n ω - center‖}

theorem euclideanAccessEvent_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (σ : ℝ)
    (start center target : EuclideanSpace ℝ (Fin d)) (ρ w : ℝ) (N : ℕ)
    (hU : ∀ n, n ≤ N → Measurable (U n)) :
    MeasurableSet (euclideanAccessEvent U σ start center target ρ w N) := by
  simp only [euclideanAccessEvent, ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter (fun i ↦ measurableSet_le
      (((EuclideanSpace.proj i).continuous.measurable.comp
        ((measurable_const.add ((hU N le_rfl).const_smul σ)).sub_const target)).abs)
      measurable_const)
  · exact MeasurableSet.iInter (fun n ↦ MeasurableSet.iInter (fun hn ↦
      measurableSet_lt measurable_const
        (((measurable_const.add ((hU n hn).const_smul σ)).sub_const center).norm)))

def euclideanRouteBlocks {d : ℕ} {Ω : Type*} (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (start center target v : EuclideanSpace ℝ (Fin d))
    (r ρ w R : ℝ) (n₀ N H : ℕ) : Set Ω :=
  ({ω | ‖σ • V n₀ ω - v‖ ≤ r} ∩
    euclideanAccessEvent (fun n ω ↦ V ((n₀ : ℝ≥0) + n) ω - V n₀ ω)
      σ (start + v) center target ρ w N) ∩
    {ω | ∀ n : ℕ, n ≤ H → ‖σ • (V (((n₀ + N : ℕ) : ℝ≥0) + n) ω - V (n₀ + N : ℕ) ω)‖ ≤ R / 8}

theorem euclidean_brownian_route_blocks_lower
    {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 3 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω)) (hVm : ∀ t, Measurable (V t))
    (start center target v : EuclideanSpace ℝ (Fin d))
    {σlo σhi σ r A M ρ w D K R : ℝ} {m n₀ N H : ℕ}
    (hσlo : 0 < σlo) (hloσ : σlo ≤ σ) (hσhi : σ ≤ σhi)
    (hr : 0 < r) (hA : 0 ≤ A) (hv : ‖v‖ ≤ A * r)
    (hnlo : r ^ 2 ≤ (n₀ : ℝ)) (hnhi : (n₀ : ℝ) ≤ 25 * r ^ 2)
    (hM : 0 ≤ M) (hK : 0 < K) (hρ : 4 * σ ≤ ρ) (hw : 0 < w)
    (hρw : ρ ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor ((gaussianBoxDensityFloor M) ^ 3 / 131072) * ρ ≤
      |(center - (start + v)) ⟨0, by omega⟩|)
    (hfar : D ≤ |(target - center) ⟨0, by omega⟩|) (hsmall : 2 * (w + ρ) ≤ D)
    (hN : 0 < N) (hsep : σ * Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |(target - (start + v)) i| + w ≤ M * σ * Real.sqrt (N : ℝ))
    (hwidth : σ * Real.sqrt (N : ℝ) ≤ K * w * Real.sqrt (d : ℝ))
    (hm : 1 ≤ m) (hvariance : (4 * σ) ^ 2 ≤ m) (hR : 0 < R)
    (hH : (H : ℝ) ≤ 2 * R ^ 2) :
    Real.exp (-(brownianAccessCost (gaussianBoxDensityFloor ((A + 1) / σlo)) (5 * σhi) +
      brownianAccessCost (gaussianBoxDensityFloor M) K + 200 * (m : ℝ) * Real.log 16) * (d : ℝ) ^ 2) ≤
      P.real (euclideanRouteBlocks V σ start center target v r ρ w R n₀ N H) := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hσ : 0 < σ := hσlo.trans_le hloσ
  let t₁ : ℝ≥0 := (n₀ + N : ℕ)
  let U := fun s ω ↦ V ((n₀ : ℝ≥0) + s) ω - V n₀ ω
  let Z := fun s ω ↦ V (t₁ + s) ω - V t₁ ω
  let E₀ : Set Ω := {ω | ‖σ • V n₀ ω - v‖ ≤ r}
  let E₁ := euclideanAccessEvent (fun n ω ↦ U (n : ℝ≥0) ω) σ (start + v) center target ρ w N
  let E₂ : Set Ω := {ω | ∀ n : ℕ, n ≤ H → ‖σ • Z (n : ℝ≥0) ω‖ ≤ R / 8}
  obtain ⟨hUG, hUm, hUc, hUcont, hUmeas⟩ := euclidean_brownian_shift_data hG hmean hcov hcont hVm (n₀ : ℝ≥0)
  obtain ⟨hZG, hZm, hZc, hZcont, hZmeas⟩ := euclidean_brownian_shift_data hG hmean hcov hcont hVm t₁
  have hpush := euclidean_brownian_initial_push_lower (by omega) hG hmean hcov hcont
    hσlo hloσ hσhi hr hA v hv (n₀ : ℝ≥0) hnlo hnhi
  have haccess := euclidean_brownian_translated_access_exp_lower hd hUG hUm hUc hUcont hUmeas
    (start + v) center target hσ hM hK hρ hw hρw hD hremote hfar hsmall hN hsep hnear hwidth
  have hconf := euclidean_brownian_diffusive_confinement_lower hZG hZm hZc hZcont hZmeas
    (by omega) hm (show 0 < 4 * σ by positivity) hvariance hR 0
    (fun i ↦ by simp only [PiLp.zero_apply, abs_zero]; positivity)
  have hconf' : Real.exp (-(200 * (m : ℝ) * Real.log 16) * (d : ℝ) ^ 2) ≤ P.real E₂ := by
    apply hconf.trans
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono
    intro ω hω n hn
    have hnR : (n : ℝ) ≤ 2 * R ^ 2 := (by exact_mod_cast hn : (n : ℝ) ≤ H).trans hH
    have hnT : (n : ℝ≥0) ≤ Real.toNNReal (2 * R ^ 2) := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      exact hnR
    have he := hω (n : ℝ≥0) ⟨zero_le, hnT⟩
    simp only [zero_add, norm_smul, Real.norm_of_nonneg (show 0 ≤ 4 * σ by positivity)] at he
    change ‖σ • Z (n : ℝ≥0) ω‖ ≤ R / 8
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    nlinarith
  have hE₀past : MeasurableSet[euclideanBrownianPast V (n₀ : ℝ≥0)] E₀ := by
    let : MeasurableSpace Ω := euclideanBrownianPast V (n₀ : ℝ≥0)
    exact measurableSet_le (((euclideanBrownianPast_eval le_rfl).const_smul σ).sub_const v).norm measurable_const
  have hE₁future : MeasurableSet[euclideanBrownianFuture V (n₀ : ℝ≥0)] E₁ := by
    let : MeasurableSpace Ω := euclideanBrownianFuture V (n₀ : ℝ≥0)
    exact euclideanAccessEvent_measurable σ (start + v) center target ρ w N
      (fun n _ ↦ euclideanBrownianFuture_eval (n₀ : ℝ≥0) n)
  have h₀₁ : P.real (E₀ ∩ E₁) = P.real E₀ * P.real E₁ :=
    euclidean_brownian_past_future_product hG hmean hcov hcont _ hE₀past hE₁future
  have htime : (n₀ : ℝ≥0) ≤ t₁ := by dsimp [t₁]; exact_mod_cast (Nat.le_add_right n₀ N)
  have hE₀₁past : MeasurableSet[euclideanBrownianPast V t₁] (E₀ ∩ E₁) := by
    let : MeasurableSpace Ω := euclideanBrownianPast V t₁
    apply MeasurableSet.inter
    · exact measurableSet_le (((euclideanBrownianPast_eval htime).const_smul σ).sub_const v).norm measurable_const
    · apply euclideanAccessEvent_measurable σ (start + v) center target ρ w N
      intro n hn
      have ht : (n₀ : ℝ≥0) + n ≤ t₁ := by
        dsimp [t₁]
        exact_mod_cast (Nat.add_le_add_left hn n₀)
      exact (euclideanBrownianPast_eval ht).sub (euclideanBrownianPast_eval htime)
  have hE₂future : MeasurableSet[euclideanBrownianFuture V t₁] E₂ := by
    let : MeasurableSpace Ω := euclideanBrownianFuture V t₁
    simp only [E₂, ofPred_forall]
    exact MeasurableSet.iInter (fun n ↦ MeasurableSet.iInter (fun _ ↦
      measurableSet_le ((euclideanBrownianFuture_eval t₁ n).const_smul σ).norm measurable_const))
  have hprod : P.real ((E₀ ∩ E₁) ∩ E₂) = P.real E₀ * P.real E₁ * P.real E₂ := by
    rw [euclidean_brownian_past_future_product hG hmean hcov hcont t₁ hE₀₁past hE₂future, h₀₁]
  have hmul := mul_le_mul (mul_le_mul hpush haccess (Real.exp_pos _).le measureReal_nonneg)
    hconf' (Real.exp_pos _).le (mul_nonneg measureReal_nonneg measureReal_nonneg)
  change _ ≤ P.real E₀ * P.real E₁ * P.real E₂ at hmul
  rw [← hprod] at hmul
  convert hmul using 1
  · rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · rfl

end Capacity
