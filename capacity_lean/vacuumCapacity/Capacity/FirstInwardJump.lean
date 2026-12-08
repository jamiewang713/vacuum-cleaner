import Capacity.BallStripBound

/-! The numerical 1/8 inward, radius-limited, obstacle-avoiding first jump
used in the annular seed. All probability inputs are derived from the
original Poisson count laws. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace Capacity

def firstInwardJumpEvent {d : ℕ} (e start : Space d) (ρ δ : ℝ)
    (F : Set (Space d)) : Set (Space d) :=
  {y | δ ≤ ⟪e, y⟫ ∧ ‖y‖ < ρ ∧ start + y ∉ F}

theorem measurableSet_firstInwardJumpEvent {d : ℕ} (e start : Space d) (ρ δ : ℝ)
    {F : Set (Space d)} (hF : MeasurableSet F) :
    MeasurableSet (firstInwardJumpEvent e start ρ δ F) := by
  exact (measurableSet_le measurable_const (show Measurable (fun y : Space d => ⟪e, y⟫) by fun_prop)).inter
    ((measurableSet_lt (measurable_norm : Measurable (fun y : Space d => ‖y‖)) measurable_const).inter
      (hF.compl.preimage (by fun_prop)))

theorem UnitPoissonCountLaw.firstJump_halfspace_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d) (e : Space d) :
    (1 / 2 : ℝ) ≤ (poissonFirstJumpLaw μ config).real {y | 0 ≤ ⟪e, y⟫} := by
  have := hProcess.firstJumpLaw_probability
  let ν := poissonFirstJumpLaw μ config
  let P := {y : Space d | 0 ≤ ⟪e, y⟫}
  let Q := {y : Space d | ⟪e, y⟫ ≤ 0}
  have hP : MeasurableSet P := measurableSet_le measurable_const (by fun_prop)
  have hmap := congrArg (fun θ : Measure (Space d) => θ P)
    (hProcess.firstJumpLaw_isometry hd (LinearIsometryEquiv.neg ℝ))
  rw [Measure.map_apply (by fun_prop) hP] at hmap
  have hpre : (LinearIsometryEquiv.neg ℝ : Space d → Space d) ⁻¹' P = Q := by
    ext y
    simp [P, Q]
  rw [hpre] at hmap
  have heq : ν.real Q = ν.real P := congrArg ENNReal.toReal hmap
  have hcover : P ∪ Q = univ := by
    ext y
    simp only [P, Q, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total 0 ⟪e, y⟫
  have hu := measureReal_union_le (μ := ν) P Q
  rw [hcover, probReal_univ, heq] at hu
  linarith

theorem exp_neg_dimension_le_one_div_32 {d : ℕ} (hd : 4 ≤ d) :
    Real.exp (-(d : ℝ)) ≤ (1 / 32 : ℝ) := by
  have hdim : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hneg : Real.exp (-(d : ℝ)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (-1) ≤ (3 / 8 : ℝ) := by linarith [Real.exp_neg_one_lt_d9]
  have hp := pow_le_pow_left₀ (Real.exp_pos (-1)).le he 4
  have hid : Real.exp (-4) = Real.exp (-1) ^ 4 := by
    simpa using Real.exp_nat_mul (-1) 4
  rw [hid] at hneg
  norm_num at hp
  linarith

/-- The manuscript's first-jump bound with all stochastic premises discharged.
The strip packing uses 3/32 and the radius tail at most 1/32. -/
theorem UnitPoissonCountLaw.firstInwardJump_lower {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 4 ≤ d)
    {e : Space d} (he : ‖e‖ = 1) (start : Space d)
    {ρ : ℝ} (hρ : 0 < ρ) (hvol : volume (ball (0 : Space d) ρ) = d)
    {F : Set (Space d)} (hF : MeasurableSet F) (hvF : volume F ≤ (1 / 4 : ℝ≥0∞)) :
    ENNReal.ofReal (1 / 8 : ℝ) ≤ poissonFirstJumpLaw μ config
      (firstInwardJumpEvent e start ρ (ρ / (16 * (d : ℝ) ^ 2)) F) := by
  have := hProcess.firstJumpLaw_probability
  let ν := poissonFirstJumpLaw μ config
  let δ := ρ / (16 * (d : ℝ) ^ 2)
  let A := firstInwardJumpEvent e start ρ δ F
  let S := ballStrip e ρ δ
  let B := (ball (0 : Space d) ρ)ᶜ
  let G := (fun y => start + y) ⁻¹' F
  have hstrip : ν.real S ≤ (3 / 32 : ℝ) := by
    have h := ((Measure.le_iff.mp (hProcess.firstJumpLaw_le_volume (by omega)))
      S (measurableSet_ballStrip e ρ δ)).trans (ballStrip_volume_le (by omega) he hρ hvol)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ν, Measure.real, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 32)] using h'
  have htail : ν.real B ≤ (1 / 32 : ℝ) := by
    change (ν B).toReal ≤ _
    rw [hProcess.firstJumpLaw_tail (by omega), hvol, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact exp_neg_dimension_le_one_div_32 hd
  have hobs : ν.real G ≤ (1 / 4 : ℝ) := by
    have hG : MeasurableSet G := hF.preimage (by fun_prop)
    have h := (Measure.le_iff.mp (hProcess.firstJumpLaw_le_volume (by omega))) G hG
    have hvg : volume G = volume F := measure_preimage_add volume start F
    rw [hvg] at h
    have h' := ENNReal.toReal_mono (by norm_num : (1 / 4 : ℝ≥0∞) ≠ ∞) (h.trans hvF)
    norm_num at h'
    exact h'
  have hcover : {y : Space d | 0 ≤ ⟪e, y⟫} ⊆ ((A ∪ S) ∪ B) ∪ G := by
    intro y hy
    by_cases hb : y ∈ B
    · exact Or.inl (Or.inr hb)
    by_cases hg : y ∈ G
    · exact Or.inr hg
    left; left
    have hr : ‖y‖ < ρ := by simpa only [B, mem_compl_iff, mem_ball, dist_zero_right, not_not] using hb
    by_cases hδ : δ ≤ ⟪e, y⟫
    · exact Or.inl ⟨hδ, hr, hg⟩
    · exact Or.inr ⟨hr, hy, lt_of_not_ge hδ⟩
  have hh := hProcess.firstJump_halfspace_lower (by omega) e
  have hc := measureReal_mono (μ := ν) hcover
  have h1 := measureReal_union_le (μ := ν) (A ∪ S ∪ B) G
  have h2 := measureReal_union_le (μ := ν) (A ∪ S) B
  have h3 := measureReal_union_le (μ := ν) A S
  have hA : (1 / 8 : ℝ) ≤ ν.real A := by linarith
  exact ENNReal.ofReal_le_of_le_toReal hA

end Capacity
