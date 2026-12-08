import Capacity.BrownianRadialBlock

/-! A uniform radial Brownian block bound for an initial point on a coordinate
axis. The scalar and transverse event probabilities and their independence
are derived; no access or radial probability estimate is assumed. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Capacity

universe u v

/-- The elementary radial block estimate with an arbitrarily small power loss.
For fixed positive eta and normalized time range, the dimension threshold
and probability constant precede all dimensions, processes, and scales.
The starting radius may be anywhere in [L/2,L-delta]. -/
theorem brownian_axis_radial_lower {η : ℝ} (hη : 0 < η)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ D c : ℝ, 9 ≤ D ∧ 0 < c ∧
      ∀ {ι : Type u} {Ω : Type v} [Fintype ι] [DecidableEq ι]
        [MeasurableSpace Ω] {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ},
      IsBrownianFamily B P → (∀ i s, Measurable (B i s)) →
      ∀ (i₀ : ι) {σ r L δ h : ℝ}, 0 < σ → 0 < L → 0 < δ → 0 < h →
        δ ≤ h → D ≤ Fintype.card ι → (Fintype.card ι : ℝ) * h ≤ L →
        L / 2 ≤ r → r ≤ L - δ → ∀ {T : ℝ≥0},
        (lo : ℝ) * h ^ 2 / σ ^ 2 ≤ T → (T : ℝ) ≤ hi * h ^ 2 / σ ^ 2 →
        c * (δ / h) ^ (1 + η) ≤ P.real (brownianAxisRadialEvent B i₀ σ r L δ h T) := by
  have hhi : (0 : ℝ) < hi := hlo.trans_le hlohi
  obtain ⟨M, cT, hM, hcT, htrans⟩ := brownian_transverse_estimate hη hhi
  let κ := 16 * M
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith
  obtain ⟨cS, hcS, hscalar⟩ := brownian_scaled_strip_uniform hlo hlohi κ
  let D := 9 + 2 * κ * (hi : ℝ)
  have hD : 9 ≤ D := by dsimp [D]; nlinarith [mul_nonneg hκ hhi.le]
  refine ⟨D, cS * cT, hD, mul_pos hcS hcT, ?_⟩
  intro ι Ω _ _ mΩ P B hB hBm i₀ σ r L δ h hσ hL hδ hh hδh hd hdh hr hrδ T hloT hThi
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have hone : 1 < Fintype.card ι := by
    have hd9 := hD.trans hd
    exact_mod_cast (show (1 : ℝ) < Fintype.card ι by linarith)
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hone i₀
  let : Nonempty {j : ι // j ≠ i₀} := ⟨⟨j, hj⟩⟩
  have hmcard : (Fintype.card {j : ι // j ≠ i₀} : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_subtype_le (fun j : ι ↦ j ≠ i₀)
  have hmh : (Fintype.card {j : ι // j ≠ i₀} : ℝ) * h ≤ L :=
    (mul_le_mul_of_nonneg_right hmcard hh.le).trans hdh
  obtain ⟨C, hC, hCm, hCc, heq⟩ := brownian_family_continuous_version hB hBm
  let drift := κ * Fintype.card ι * σ ^ 2 / L
  have hdrift : |drift * h / σ ^ 2| ≤ κ := by
    have he : drift * h / σ ^ 2 = κ * Fintype.card ι * h / L := by
      dsimp [drift]
      field_simp
    rw [he, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hdh hκ]
  let S := brownianScaledStrip (C i₀) σ δ h drift T
  let E := brownianLinearEnvelope (fun (j : {j : ι // j ≠ i₀}) s ω ↦ σ * C j s ω)
    (δ * L / 8) (16 * M * Fintype.card {j : ι // j ≠ i₀} * σ ^ 2) T
  have hs : cS * (δ / h) ≤ P.real S :=
    hscalar (hC.coordinate i₀) (hCm i₀) hσ hδ hh hδh hdrift hloT hThi
  have ht : cT * (δ / h) ^ η ≤ P.real E :=
    htrans (hC.reindex (fun j : {j : ι // j ≠ i₀} ↦ (j : ι)) Subtype.val_injective)
      (fun j s ↦ hCm j s) hσ hδ hh hL hδh hmh hThi
  let ms := MeasurableSpace.comap (fun ω s ↦ C i₀ s ω) inferInstance
  let mt := MeasurableSpace.comap
    (fun ω (q : {j : ι // j ≠ i₀} × ℝ≥0) ↦ C q.1 q.2 ω) inferInstance
  have hSm : MeasurableSet[ms] S := by
    let : MeasurableSpace Ω := ms
    apply brownianScaledStrip_measurable (hCc i₀)
    intro s
    exact (measurable_pi_apply s).comp (comap_measurable (fun ω s ↦ C i₀ s ω))
  have hEm : MeasurableSet[mt] E := by
    apply brownianLinearEnvelope_measurable (fun (j : {j : ι // j ≠ i₀}) ω ↦
      (hCc j ω).const_mul σ)
    intro j s _
    exact ((measurable_pi_apply (j, s)).comp
      (comap_measurable (fun ω (q : {j : ι // j ≠ i₀} × ℝ≥0) ↦ C q.1 q.2 ω))).const_mul σ
  have hind := (hC.indep_coordinate_complement (mΩ := mΩ) i₀).meas_inter hSm hEm
  have hprod : P.real (S ∩ E) = P.real S * P.real E := by
    change (P (S ∩ E)).toReal = _
    rw [hind, ENNReal.toReal_mul]
    rfl
  have hprob : (cS * cT) * (δ / h) ^ (1 + η) ≤ P.real (S ∩ E) := by
    rw [hprod]
    calc
      _ = (cS * (δ / h)) * (cT * (δ / h) ^ η) := by
        rw [Real.rpow_add (div_pos hδ hh), Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul hs ht (by positivity) measureReal_nonneg
  have hsub : S ∩ E ⊆ brownianAxisRadialEvent C i₀ σ r L δ h T :=
    brownian_scalar_transverse_imply_radial C i₀ hσ hL hδ hh (by linarith) le_rfl
      hhi.le hδh hdh hd hThi hr hrδ
  have hev : brownianAxisRadialEvent C i₀ σ r L δ h T =ᵐ[P]
      brownianAxisRadialEvent B i₀ σ r L δ h T := by
    filter_upwards [heq] with ω hω
    have hpos (s : ℝ≥0) : brownianAxisPosition C i₀ σ r s ω =
        brownianAxisPosition B i₀ σ r s ω := by
      apply congrArg (WithLp.toLp 2)
      funext i
      rw [hω i s]
    apply propext
    change ((∀ s ∈ Icc 0 T, ‖brownianAxisPosition C i₀ σ r s ω‖ < L - δ / 4) ∧
      ‖brownianAxisPosition C i₀ σ r T ω‖ < L - 2 * h) ↔
      ((∀ s ∈ Icc 0 T, ‖brownianAxisPosition B i₀ σ r s ω‖ < L - δ / 4) ∧
      ‖brownianAxisPosition B i₀ σ r T ω‖ < L - 2 * h)
    simp only [hpos]
  rw [← measureReal_congr hev]
  exact hprob.trans (measureReal_mono hsub)

end Capacity
