import Paper62.SphericalProjection

/-! A surface probability bound for arbitrary one-coordinate intervals. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace Capacity.Paper62

private theorem ball_slab {n k : ℕ} (hn : 0 < n) (U : Space n ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Space k))
    (a b : ℝ) :
    volume ({y : Space n | (U y).fst ∈ Icc a b} ∩ ball 0 1) ≤
      ENNReal.ofReal (b-a) * 2^n * volume (ball (0 : Space n) 1) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hp : MeasurePreserving (fun y : Space n => (U y).ofLp) volume volume :=
    (WithLp.volume_preserving_ofLp ℝ (Space k)).comp U.measurePreserving
  have hc : volume (ball (0 : Space k) 1) ≤ (2 : ℝ≥0∞)^n * volume (ball (0 : Space n) 1) := by
    let C := Icc (0 : ℝ) 1 ×ˢ ball (0 : Space k) 1
    have hm : MeasurableSet C := measurableSet_Icc.prod measurableSet_ball
    have he : volume (ball (0 : Space k) 1) = volume C := by
      change _ = (volume.prod volume) _
      simp [C, Measure.prod_prod]
    rw [he, ← hp.measure_preimage hm.nullMeasurableSet]
    calc
      _ ≤ volume (ball (0 : Space n) 2) := by
        apply measure_mono
        intro y hy
        obtain ⟨ht, hv⟩ := hy
        have ht' : 0 ≤ (U y).fst ∧ (U y).fst ≤ 1 := ht
        have hv' : ‖(U y).snd‖ < 1 := mem_ball_zero_iff.mp hv
        have heq := WithLp.prod_norm_sq_eq_of_L2 (U y)
        rw [U.norm_map, Real.norm_eq_abs, abs_of_nonneg ht'.1] at heq
        apply mem_ball_zero_iff.mpr
        nlinarith [sq_nonneg (‖y‖-2), mul_nonneg ht'.1 (sub_nonneg.mpr ht'.2),
          mul_pos (sub_pos.mpr hv') (show 0 < 1 + ‖(U y).snd‖ by positivity)]
      _ = _ := by rw [Measure.addHaar_ball volume 0 (by norm_num : (0 : ℝ) ≤ 2),
        finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hh : {y : Space n | (U y).fst ∈ Icc a b} ∩ ball 0 1 ⊆
      (fun y : Space n => (U y).ofLp) ⁻¹' (Icc a b ×ˢ ball (0 : Space k) 1) := by
    rintro y ⟨h₁,h₂⟩
    exact ⟨h₁, mem_ball_zero_iff.mpr ((WithLp.norm_snd_le (p := 2) ℝ (U y)).trans_lt
      (by simpa only [U.norm_map] using mem_ball_zero_iff.mp h₂))⟩
  apply (measure_mono hh).trans
  rw [hp.measure_preimage (measurableSet_Icc.prod measurableSet_ball).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, mul_assoc]
  exact mul_le_mul_right hc _

/-- In every dimension at least three the probability of any interval of
axial projections is bounded by its length times an absolute exponential. -/
theorem uniformDirection_strip {d : ℕ} (hd : 3 ≤ d) (e : Space d) (he : ‖e‖ = 1)
    (a b : ℝ) :
    uniformDirection d {θ | ⟪e, θ.1⟫ ∈ Icc a b} ≤ ENNReal.ofReal (b-a) * 2^(d-2) := by
  let n := d-2
  let k := d-3
  have hT : Module.finrank ℝ (WithLp 2 (Space n × ℂ)) = d := by
    rw [(WithLp.linearEquiv 2 ℝ (Space n × ℂ)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, Complex.finrank_real_complex]
    dsimp [n]; omega
  have hU : Module.finrank ℝ (WithLp 2 (ℝ × Space k)) = n := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Space k)).finrank_eq, Module.finrank_prod,
      Module.finrank_self, finrank_euclideanSpace_fin]
    dsimp [n,k]; omega
  let U := ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × Space k))).reindex (finCongr hU)).repr.symm
  let T₀ := ((stdOrthonormalBasis ℝ (WithLp 2 (Space n × ℂ))).reindex (finCongr hT)).repr.symm
  let v : WithLp 2 (ℝ × Space k) := WithLp.toLp 2 (1,0)
  let w : WithLp 2 (Space n × ℂ) := WithLp.toLp 2 (U.symm v,0)
  have hv : ‖v‖ = 1 := by simp [v]
  have hw : ‖w‖ = 1 := by simp [w, hv]
  let R := (ℝ ∙ (e - T₀.symm w))ᗮ.reflection
  have hR : R e = T₀.symm w := Submodule.reflection_sub (by simp [he, hw])
  let T := R.trans T₀
  have hTe : T e = w := by simp [T, hR]
  have hcoord (y : Space d) : ⟪e,y⟫ = (U (T y).fst).fst := by
    rw [← T.inner_map_map e y, hTe, WithLp.prod_inner_apply]
    change ⟪U.symm v, (T y).fst⟫ + ⟪(0 : ℂ),(T y).snd⟫ = _
    rw [inner_zero_left, add_zero, ← U.inner_map_map, U.apply_symm_apply, WithLp.prod_inner_apply]
    simp [v]
  let S := {y : Space n | (U y).fst ∈ Icc a b}
  have hm : MeasurableSet S := measurableSet_Icc.preimage (by fun_prop)
  have heq : {θ : sphere (0 : Space d) 1 | ⟪e, θ.1⟫ ∈ Icc a b} =
      (fun θ : sphere (0 : Space d) 1 => (T θ.1).fst) ⁻¹' S := by
    ext θ
    exact iff_of_eq (congrArg (· ∈ Icc a b) (hcoord θ.1))
  rw [heq, ← Measure.map_apply (by fun_prop) hm, uniformDirection_codimTwo_projection (by omega) T,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hm]
  have hb := ENNReal.inv_mul_cancel (measure_ball_pos (volume : Measure (Space n)) 0 zero_lt_one).ne'
    (measure_ball_lt_top ..).ne
  apply (mul_le_mul_right (ball_slab (by dsimp [n]; omega) U a b) _).trans_eq
  rw [mul_left_comm, hb, mul_one]

/-- A shell of half-width `s` on a translated sphere. Multiplication by
the distance to its center keeps the bound valid also at the origin. -/
theorem uniformDirection_shell {d : ℕ} (hd : 3 ≤ d) (x : Space d) {b r s : ℝ}
    (hb : 0 < b) (hsr : s ≤ r) :
    uniformDirection d {θ | dist (b • θ.1) x ∈ Icc (r-s) (r+s)} * ENNReal.ofReal ‖x‖ ≤
      ENNReal.ofReal (2*r*s/b) * 2^(d-2) := by
  by_cases hx : x = 0
  · simp [hx]
  have hx₀ := norm_pos_iff.mpr hx
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hx]
  let l := (b^2 + ‖x‖^2 - (r+s)^2) / (2*b*‖x‖)
  let h := (b^2 + ‖x‖^2 - (r-s)^2) / (2*b*‖x‖)
  have hden : 0 < 2*b*‖x‖ := by positivity
  have hsub : {θ : sphere (0 : Space d) 1 | dist (b • θ.1) x ∈ Icc (r-s) (r+s)} ⊆
      {θ | ⟪e, θ.1⟫ ∈ Icc l h} := by
    intro θ ht
    have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr hsr) ht.1 2
    have h₂ := pow_le_pow_left₀ dist_nonneg ht.2 2
    have hsq : dist (b • θ.1) x ^ 2 = b^2 + ‖x‖^2 - (2*b*‖x‖)*⟪e,θ.1⟫ := by
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hb, ← real_inner_comm θ.1 x]
      simp [e, real_inner_smul_left]
      field_simp
      ring
    rw [hsq] at h₁ h₂
    exact ⟨(div_le_iff₀ hden).mpr (by linarith), (le_div_iff₀ hden).mpr (by linarith)⟩
  apply (mul_le_mul_left ((measure_mono hsub).trans (uniformDirection_strip hd e he l h)) _).trans_eq
  have heq : (h-l)*‖x‖ = 2*r*s/b := by dsimp [h,l]; field_simp; ring
  rw [mul_right_comm, ← ENNReal.ofReal_mul' (norm_nonneg _), heq]

end Capacity.Paper62
