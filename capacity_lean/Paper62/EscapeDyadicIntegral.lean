import Paper62.UnbufferedLevelVolume
import Capacity.DyadicCutoff

/-! Dyadic summation for the unbuffered spatial integral, including
the remainder and the absolute logarithmic bound on the number of levels. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem escape_dyadic_depth {v : ℝ} (hv : 0 ≤ v) :
    ∃ J : ℕ, dyadic J*v ≤ 1 ∧ (J:ℝ) ≤ 3*(1+Real.log (2+v)) := by
  let q := (1+v)⁻¹
  have hq : 0 < q := inv_pos.mpr (by linarith)
  let k := dyadicCutoffDepth q
  obtain ⟨h,_,hk⟩ := dyadicCutoffDepth_properties hq
  refine ⟨k+1,?_,?_⟩
  · rw [dyadic_succ]
    have hq' : q*(1+v) = 1 := inv_mul_cancel₀ (by linarith)
    have hd : dyadic k/2 ≤ q := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hd hv]
  · have hlog := Real.log_nonneg (show 1 ≤ 1+v by linarith)
    have hmon := Real.log_le_log (show 0 < 1+v by linarith) (show 1+v ≤ 2+v by linarith)
    rw [show -Real.log q = Real.log (1+v) by simp [q],max_eq_right (div_nonneg hlog (Real.log_pos (by norm_num)).le)] at hk
    have hmul := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hk
    have hl : (1:ℝ)/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    dsimp [k]
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (dyadicCutoffDepth q))]

private theorem integral_of_dyadic_levels {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (f : X → ℝ≥0∞) (mf : Measurable f) (hf : ∀ x, f x ≤ 1) (J : ℕ) {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v)
    (mass : ν univ ≤ ENNReal.ofReal v)
    (levels : ∀ j < J, ν {x | ENNReal.ofReal (dyadic (j+1)) ≤ f x} ≤ ENNReal.ofReal (b/dyadic (j+1))) :
    ∫⁻ x, f x ∂ν ≤ ENNReal.ofReal (dyadic J*v+2*J*b) := by
  let S j := {x | ENNReal.ofReal (dyadic (j+1)) ≤ f x}
  let g j := (S j).indicator fun _ => ENNReal.ofReal (dyadic j)
  have ms j : MeasurableSet (S j) := measurableSet_le measurable_const mf
  have mg j : Measurable (g j) := measurable_const.indicator (ms j)
  have pt (x : X) : f x ≤ ENNReal.ofReal (dyadic J) + ∑ j ∈ Finset.range J, g j x := by
    have ht : f x ≠ ∞ := (lt_of_le_of_lt (hf x) ENNReal.one_lt_top).ne
    have e := dyadic_envelope (f x).toReal (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hf x)) J
    let a j := if dyadic (j+1) ≤ (f x).toReal then dyadic j else 0
    have ha j : 0 ≤ a j := by dsimp [a]; split_ifs <;> first | exact (dyadic_pos _).le | exact le_rfl
    have hg j : ENNReal.ofReal (a j) = g j x := by
      have he : x ∈ S j ↔ dyadic (j+1) ≤ (f x).toReal := ENNReal.ofReal_le_iff_le_toReal ht
      by_cases hs : x ∈ S j
      · simp [a,g,hs,he.mp hs]
      · have hn : ¬ dyadic (j+1) ≤ (f x).toReal := fun h => hs (he.mpr h)
        simp [a,g,hs,hn]
    calc
      _ = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal ht).symm
      _ ≤ ENNReal.ofReal (dyadic J + ∑ j ∈ Finset.range J, a j) := ENNReal.ofReal_le_ofReal e
      _ = _ := by rw [ENNReal.ofReal_add (dyadic_pos _).le (Finset.sum_nonneg fun j _ => ha j),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => ha j)]; simp_rw [hg]
  have ig (j : ℕ) (hj : j ∈ Finset.range J) : ∫⁻ x, g j x ∂ν ≤ ENNReal.ofReal (2*b) := by
    dsimp only [g]
    rw [lintegral_indicator_const (ms j)]
    apply (mul_le_mul_right (levels j (Finset.mem_range.mp hj)) _).trans_eq
    rw [← ENNReal.ofReal_mul (dyadic_pos _).le,dyadic_succ]
    congr 1
    field_simp [(dyadic_pos j).ne']
  apply (lintegral_mono pt).trans
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_finsetSum _ (fun j _ => mg j)]
  calc
    _ ≤ ENNReal.ofReal (dyadic J)*ENNReal.ofReal v + ∑ _j ∈ Finset.range J, ENNReal.ofReal (2*b) :=
      add_le_add (mul_le_mul_right mass _) (Finset.sum_le_sum ig)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (dyadic_pos _).le,
        ← ENNReal.ofReal_add (mul_nonneg (dyadic_pos _).le hv) (by positivity)]
      congr 1
      ring

theorem unbuffered_capacity_of_levels {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (D : Set (Space d)) {U : Set (Space d)} (mU : MeasurableSet U) (x : Space d) (s : ℝ)
    (A : Set (Space d)) (mA : MeasurableSet A) (m H J : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (levels : ∀ j < J, volume (unbufferedLevel μ cfg D U (ball x (2*s)) A m H (ENNReal.ofReal (dyadic (j+1)))) ≤
      ENNReal.ofReal (b/dyadic (j+1))) :
    unbufferedEscapeCapacity μ cfg D U x s A m H ≤ ENNReal.ofReal (dyadic J*volume.real (ball x (2*s))+2*J*b) := by
  let := hp.isProbabilityMeasure
  let Q := ball x (2*s)
  let f := escapeProbability μ cfg D U Q A m H
  have mf : Measurable f := measurable_escapeProbability hc D mU measurableSet_ball (fun _ => A)
    (mA.preimage measurable_snd) measurable_id m H
  refine integral_of_dyadic_levels (volume.restrict (A ∩ Q)) f mf ?_ J hb measureReal_nonneg ?_ ?_
  · intro z
    let := hp.greedyLaw_isProbabilityMeasure z
    exact prob_le_one (μ := poissonGreedyLaw μ cfg z)
  · rw [Measure.restrict_apply_univ,Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact measure_mono inter_subset_right
  · intro j hj
    rw [Measure.restrict_apply (measurableSet_le measurable_const mf),inter_comm]
    exact levels j hj

end Capacity.Paper62
