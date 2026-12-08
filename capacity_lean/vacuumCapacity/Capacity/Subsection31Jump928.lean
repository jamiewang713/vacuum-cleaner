import Capacity.Subsection31Definitions928
import Capacity.DemonRegionalVolumeGeometry

/-! The unconditional jump estimate in subsection 3.1. The probabilistic
input is the proved Poisson volume martingale estimate, not H1 or H2. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Draft928

theorem measurableSet_jumpEvent {d : ℕ} (N : ℕ) (a : ℝ) :
    MeasurableSet (jumpEvent (d := d) N a) := by
  unfold jumpEvent
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  by_cases hn : n < N
  · simp only [hn, true_and]
    exact measurableSet_lt measurable_const
      ((measurable_pi_apply n).dist (measurable_pi_apply (n + 1)))
  · simp [hn]

theorem regionalDiscoveryCount_univ {d : ℕ} {Ω E : Type*}
    [MeasurableSpace E] {D : Set (Space d)}
    (config : Ω → Configuration d) (π : Demon.Policy d D E)
    (start : Space d) (N : ℕ) (p : E × Ω) :
    Demon.regionalDiscoveryCount config π start Set.univ N p = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [Demon.regionalDiscoveryCount, ih]

theorem ball_volume_real {d : ℕ} (hd : 0 < d) (z : Space d) {a : ℝ} (ha : 0 ≤ a) :
    (volume (ball z a)).toReal = unitBallCoefficient d * a ^ d := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal ha]
  change a ^ d * (ENNReal.ofReal (unitBallCoefficient d)).toReal = _
  rw [ENNReal.toReal_ofReal (unitBallCoefficient_nonneg d)]
  ring

theorem history_mono {d : ℕ} (W : Path d) : Monotone (pathHistory W) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

theorem jump_ball_le_history {d : ℕ} (hd : 0 < d) (W : Path d) {n N : ℕ}
    (hn : n < N) {a : ℝ} (ha : 0 ≤ a)
    (hjump : a < dist (W n) (W (n + 1))) :
    unitBallCoefficient d * a ^ d ≤ (volume (pathHistory W N)).toReal := by
  rw [← ball_volume_real hd (W n) ha]
  apply ENNReal.toReal_mono (pathHistory_bounded W N).measure_lt_top.ne
  apply measure_mono
  intro z hz
  apply history_mono W (show n + 1 ≤ N by omega)
  exact Or.inr (Or.inr (Or.inr ((ball_subset_ball hjump.le) hz)))

/-- The precise 2^N exp(-kappa_d a^d/2) estimate for the actual Poisson cleaner. -/
theorem poisson_jump_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    poissonGreedyLaw μ config start (jumpEvent N a) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N * Real.exp (-(unitBallCoefficient d * a ^ d) / 2)) := by
  let : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let π := Demon.stay (Set.univ : Set (Space d)) Unit
  let W := fun p : Unit × Ω => Demon.path (config p.2).1 π p.1 start
  let u := unitBallCoefficient d * a ^ d / 2 - Real.log 2 * N
  have hw : Measurable W :=
    (Demon.measurable_path π MeasurableSet.univ start).comp
      ((hc.comp measurable_snd).prodMk measurable_fst)
  have ht := hProcess.demon_swept_volume_excess_tail hc hd
    (Measure.dirac ()) π MeasurableSet.univ start MeasurableSet.univ u
  have hbound : ((Measure.dirac ()).prod μ) (W ⁻¹' jumpEvent N a) ≤
      ENNReal.ofReal (Real.exp (-u)) := by
    apply (measure_mono_ae ?_).trans ht
    have hi : ∀ᵐ p : Unit × Ω ∂(Measure.dirac ()).prod μ,
        (config p.2).1.Infinite :=
      Measure.quasiMeasurePreserving_snd.ae (hProcess.ae_infinite hd)
    filter_upwards [hi] with p hp
    rintro ⟨n, hn, hj⟩
    have he (k : ℕ) := Demon.stay_eq_greedy (D := Set.univ)
      (config p.2).2 hp p.1 start k
    have hpath : W p = greedyPath (config p.2).1 start :=
      funext (fun k => (he k).1)
    have hv := jump_ball_le_history hd (W p) hn ha.le hj
    refine ⟨N, ?_⟩
    rw [regionalDiscoveryCount_univ, Set.inter_univ]
    rw [(he N).2, ← hpath]
    dsimp [u]
    linarith
  have heq : ((Measure.dirac ()).prod μ) (W ⁻¹' jumpEvent N a) =
      poissonGreedyLaw μ config start (jumpEvent N a) := by
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left
      ((measurableSet_jumpEvent N a).preimage hw)]
    rw [poissonGreedyLaw, Measure.map_apply_of_aemeasurable
      (hProcess.greedyPath_aemeasurable start) (measurableSet_jumpEvent N a)]
    apply measure_congr
    filter_upwards [hProcess.ae_infinite hd] with ω hi
    have he : W ((), ω) = greedyPath (config ω).1 start :=
      funext (fun k => (Demon.stay_eq_greedy (D := Set.univ)
        (config ω).2 hi () start k).1)
    exact congrArg (fun w => w ∈ jumpEvent N a) he
  rw [heq] at hbound
  convert hbound using 1
  congr 1
  dsimp [u]
  rw [neg_sub, Real.exp_sub, mul_comm (Real.log 2) (N : ℝ), Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2),
    neg_div, Real.exp_neg, div_eq_mul_inv]
  simp only [div_eq_mul_inv]

theorem poisson_jump_bound_min {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    poissonGreedyLaw μ config start (jumpEvent N a) ≤
      min 1 (ENNReal.ofReal ((2 : ℝ) ^ N *
        Real.exp (-(unitBallCoefficient d * a ^ d) / 2))) := by
  let : IsProbabilityMeasure (poissonGreedyLaw μ config start) :=
    hProcess.greedyLaw_isProbabilityMeasure start
  apply le_min _ (poisson_jump_bound hProcess hc hd start N ha)
  simpa using measure_mono (μ := poissonGreedyLaw μ config start)
    (Set.subset_univ (jumpEvent N a))

def jumpThreshold (d : ℕ) (ε : ℝ) : ℝ :=
  max 1 ((4 / unitBallCoefficient d) ^ (1 / ((d : ℝ) * ε - 1)))

theorem jumpThreshold_volume {d : ℕ} {ε t : ℝ}
    (hε : 1 < (d : ℝ) * ε) (ht : jumpThreshold d ε ≤ t) :
    4 * t ≤ unitBallCoefficient d * (t ^ ε) ^ d := by
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hk := unitBallCoefficient_pos d
  have he : 0 < (d : ℝ) * ε - 1 := by linarith
  have hb := (le_max_right _ _).trans ht
  have hp : 4 / unitBallCoefficient d ≤ t ^ ((d : ℝ) * ε - 1) := by
    calc
      _ = ((4 / unitBallCoefficient d) ^ (1 / ((d : ℝ) * ε - 1))) ^
          ((d : ℝ) * ε - 1) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hb he.le
  have hp' : 4 ≤ unitBallCoefficient d * t ^ ((d : ℝ) * ε - 1) := by
    exact (div_le_iff₀ hk).mp hp |>.trans_eq (mul_comm _ _)
  have hpow : (t ^ ε) ^ d = t * t ^ ((d : ℝ) * ε - 1) := by
    calc
      _ = t ^ (ε * d) := by
        rw [← Real.rpow_natCast (t ^ ε) d, ← Real.rpow_mul ht0.le]
      _ = t ^ (1 + ((d : ℝ) * ε - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add ht0, Real.rpow_one]
  rw [hpow]
  nlinarith [mul_le_mul_of_nonneg_right hp' ht0.le]

/-- Explicit large-t consequence, with exactly the threshold in the draft. -/
theorem poisson_jump_exp_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) {ε : ℝ} {t : ℕ}
    (hε : 1 < (d : ℝ) * ε) (ht : jumpThreshold d ε ≤ (t : ℝ)) :
    poissonGreedyLaw μ config start (jumpEvent t ((t : ℝ) ^ ε)) ≤
      ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  have ht1 : (1 : ℝ) ≤ t := (le_max_left _ _).trans ht
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht1
  apply (poisson_jump_bound hProcess hc hd start t
    (Real.rpow_pos_of_pos ht0 ε)).trans
  apply ENNReal.ofReal_le_ofReal
  have hv := jumpThreshold_volume hε ht
  have hl : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [show (2 : ℝ) ^ t = Real.exp ((t : ℝ) * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)],
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hl ht0.le]

end Capacity.Draft928
