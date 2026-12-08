import Paper62.CutoffIsotropy
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Projection of surface probability along a two-dimensional orthogonal complement. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace Capacity.Paper62

/-- Squared radius sends planar area to constant density on the positive half-line. -/
private theorem plane_sqNorm_map :
    (volume : Measure ℂ).map (fun z => ‖z‖ ^ 2) =
      (NNReal.pi : ℝ≥0∞) • volume.restrict (Ioi (0 : ℝ)) := by
  let μ := (volume : Measure ℂ).map (fun z => ‖z‖ ^ 2)
  let ν := (NNReal.pi : ℝ≥0∞) • volume.restrict (Ioi (0 : ℝ))
  have hν (t : ℝ) : ν (Iic t) = ENNReal.ofReal t * NNReal.pi := by
    change ((NNReal.pi : ℝ≥0∞) • volume.restrict (Ioi (0 : ℝ))) (Iic t) = _
    rw [Measure.smul_apply, smul_eq_mul]
    simp [Measure.restrict_apply, inter_comm (Iic t), Ioi_inter_Iic, mul_comm]
  have hμ (t : ℝ) : μ (Iic t) = ν (Iic t) := by
    rw [hν, show μ (Iic t) = volume ((fun z : ℂ => ‖z‖ ^ 2) ⁻¹' Iic t) from
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    by_cases ht : 0 ≤ t
    · have he : (fun z : ℂ => ‖z‖ ^ 2) ⁻¹' Iic t = closedBall 0 (Real.sqrt t) := by
        ext z
        simp [Real.le_sqrt (norm_nonneg z) ht, mem_closedBall]
      rw [he, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt ht]
    · have he : (fun z : ℂ => ‖z‖ ^ 2) ⁻¹' Iic t = ∅ := by
        ext z
        simp [not_le.mpr (lt_of_lt_of_le (lt_of_not_ge ht) (sq_nonneg ‖z‖))]
      simp [he, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ht)]
  have hfin (a : ℝ) : ν (Iic a) ≠ ∞ := by rw [hν]; finiteness
  apply Measure.ext_of_Ioc' μ ν
  · intro a b _
    exact (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) ((hμ b).trans_ne (hfin b)).lt_top).ne
  · intro a b hab
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
      ((hμ a).trans_ne (hfin a)), measure_sdiff (Iic_subset_Iic.mpr hab.le)
      nullMeasurableSet_Iic (hfin a), hμ, hμ]

/-- After retaining the first coordinates and the total squared radius, each
horizontal section carries constant density in the remaining planar squared radius. -/
private theorem volume_sqRadius_sections {n : ℕ} {B : Set (Space n × ℝ)} (hB : MeasurableSet B) :
    volume ((fun p : Space n × ℂ => (p.1, ‖p.1‖^2 + ‖p.2‖^2)) ⁻¹' B) =
      (NNReal.pi : ℝ≥0∞) * ∫⁻ t : ℝ, volume {y : Space n | ‖y‖^2 < t ∧ (y,t) ∈ B} := by
  let D := {p : Space n × ℝ | ‖p.1‖^2 < p.2 ∧ p ∈ B}
  have hD : MeasurableSet D := (measurableSet_lt (by fun_prop) measurable_snd).inter hB
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (hB.preimage (by fun_prop))]
  have hsec (y : Space n) :
      volume {z : ℂ | (y, ‖y‖^2 + ‖z‖^2) ∈ B} =
        (NNReal.pi : ℝ≥0∞) * volume (Prod.mk y ⁻¹' D) := by
    let S := (fun q : ℝ => (y, ‖y‖^2 + q)) ⁻¹' B
    have hS : MeasurableSet S := hB.preimage (by fun_prop)
    change volume ((fun z : ℂ => ‖z‖^2) ⁻¹' S) = _
    rw [← Measure.map_apply (by fun_prop) hS, plane_sqNorm_map, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hS]
    congr 1
    have he : S ∩ Ioi 0 = (fun q : ℝ => ‖y‖^2 + q) ⁻¹' (Prod.mk y ⁻¹' D) := by
      ext q
      simp [S, D, and_comm]
    rw [he, measure_preimage_add]
  change (∫⁻ y : Space n, volume {z : ℂ | (y, ‖y‖^2 + ‖z‖^2) ∈ B}) = _
  simp_rw [hsec]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hD), ← Measure.prod_apply hD,
    Measure.prod_apply_symm hD]
  rfl

private theorem projected_surface {d n : ℕ} (T : Space d ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℂ))
    (A : Set (Space n)) (hA : MeasurableSet A) :
    volume.toSphere {θ : sphere (0 : Space d) 1 | (T θ.1).fst ∈ A} =
      (d * (NNReal.pi : ℝ≥0∞) *
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt t ^ n)) *
        volume (A ∩ ball 0 1) := by
  let B := {p : Space n × ℝ | p.2 ∈ Ioo 0 1 ∧ (Real.sqrt p.2)⁻¹ • p.1 ∈ A}
  have hB : MeasurableSet B := (measurableSet_Ioo.preimage measurable_snd).inter
    (hA.preimage (by fun_prop))
  let F := fun p : Space n × ℂ => (p.1, ‖p.1‖^2 + ‖p.2‖^2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hs : MeasurableSet {θ : sphere (0 : Space d) 1 | (T θ.1).fst ∈ A} :=
    hA.preimage (by fun_prop)
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' {θ : sphere (0 : Space d) 1 | (T θ.1).fst ∈ A}) =
      (fun w => (T w).ofLp) ⁻¹' (F ⁻¹' B) := by
    ext w
    have he : ‖(T w).fst‖^2 + ‖(T w).snd‖^2 = ‖w‖^2 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, T.norm_map]
    change _ ↔ (‖(T w).fst‖^2 + ‖(T w).snd‖^2 ∈ Ioo 0 1 ∧
      (Real.sqrt (‖(T w).fst‖^2 + ‖(T w).snd‖^2))⁻¹ • (T w).fst ∈ A)
    rw [he, Real.sqrt_sq (norm_nonneg _)]
    constructor
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,rfl⟩
      have hn : ‖r • θ.1‖ = r := by simp [norm_smul, abs_of_pos hr.1]
      rw [hn, T.map_smul]
      exact ⟨⟨sq_pos_of_pos hr.1, by nlinarith [hr.2, hr.1, mul_pos hr.1 (sub_pos.mpr hr.2)]⟩,
        by change r⁻¹ • (r • (T θ.1).fst) ∈ A; simpa [hr.1.ne'] using hθ⟩
    · rintro ⟨hr,hy⟩
      have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (fun hz => by simpa [← hz] using hr.1)
      have hlt : ‖w‖ < 1 := by nlinarith [hr.2, sq_nonneg (‖w‖-1)]
      let θ : sphere (0 : Space d) 1 := ⟨‖w‖⁻¹ • w, by simp [norm_smul, hp.ne']⟩
      refine ⟨‖w‖, ⟨hp,hlt⟩, _, ⟨θ, ?_,rfl⟩, ?_⟩
      · change (T (‖w‖⁻¹ • w)).fst ∈ A
        rw [T.map_smul]
        exact hy
      · simp [θ, hp.ne']
  have hpres : MeasurePreserving (fun w : Space d => (T w).ofLp) volume volume :=
    (WithLp.volume_preserving_ofLp (Space n) ℂ).comp T.measurePreserving
  rw [Measure.toSphere_apply' _ hs, hcone, hpres.measure_preimage (hB.preimage hF).nullMeasurableSet,
    finrank_euclideanSpace_fin, volume_sqRadius_sections hB]
  have hslice (t : ℝ) : volume {y : Space n | ‖y‖^2 < t ∧ (y,t) ∈ B} =
      (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (Real.sqrt t ^ n) *
        volume (A ∩ ball 0 1)) t := by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have hscale := Measure.addHaar_smul_of_nonneg volume (Real.sqrt_nonneg t)
          (A ∩ ball 0 1)
      rw [finrank_euclideanSpace_fin] at hscale
      rw [indicator_of_mem ht, ← hscale]
      congr 1
      have hp := Real.sqrt_pos.mpr ht.1
      ext y
      constructor
      · rintro ⟨hy,_,hA'⟩
        refine ⟨(Real.sqrt t)⁻¹ • y, ⟨hA', ?_⟩, by simp [hp.ne']⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
        exact (inv_mul_lt_iff₀ hp).mpr (by simpa using (Real.lt_sqrt (norm_nonneg _)).mpr hy)
      · rintro ⟨v,⟨hv,hv'⟩,rfl⟩
        refine ⟨?_, ht, by simpa [hp.ne'] using hv⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_pow, Real.sq_sqrt ht.1.le]
        have h := mem_ball_zero_iff.mp hv'
        nlinarith [mul_pos ht.1 (sub_pos.mpr (show ‖v‖^2 < 1 by
          nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1 + ‖v‖ by positivity)]))]
    · have hnot : ¬(0 < t ∧ t < 1) := ht
      simp [B, ht, hnot]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const'' _ (by fun_prop)]
  ring

/-- In an orthogonal splitting with a planar complement, the projection of
a uniform direction is uniform volume on the open unit ball. -/
theorem uniformDirection_codimTwo_projection {d n : ℕ} (hd : 0 < d)
    (T : Space d ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℂ)) :
    (uniformDirection d).map (fun θ => (T θ.1).fst) =
      (volume (ball (0 : Space n) 1))⁻¹ • volume.restrict (ball 0 1) := by
  have hu := projected_surface T univ MeasurableSet.univ
  simp only [mem_univ, ofPred_true, univ_inter] at hu
  have hsurf : volume.toSphere (univ : Set (sphere (0 : Space d) 1)) ≠ 0 := by
    rw [sphere_mass928 hd]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (Nat.cast_pos.mpr hd) (unitBallCoefficient_pos d))).ne'
  have hball := (measure_ball_pos (volume : Measure (Space n)) 0 zero_lt_one).ne'
  have hballFin : volume (ball (0 : Space n) 1) ≠ ∞ := (measure_ball_lt_top ..).ne
  ext1 A hA
  rw [Measure.map_apply (by fun_prop) hA, uniformDirection, Measure.smul_apply, smul_eq_mul,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  change _ * volume.toSphere {θ : sphere (0 : Space d) 1 | (T θ.1).fst ∈ A} = _
  rw [projected_surface T A hA, ← mul_assoc]
  congr 1
  apply (ENNReal.mul_left_inj hball hballFin).mp
  rw [mul_assoc, ← hu, ENNReal.inv_mul_cancel hsurf (measure_ne_top _ _),
    ENNReal.inv_mul_cancel hball hballFin]

end Capacity.Paper62
