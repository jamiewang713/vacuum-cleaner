import Paper62.SphericalCapIntegral
import Paper62.SphericalStrip

/-! The isotropic small-ball estimate (2.4) in physical Euclidean coordinates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal BigOperators

namespace Capacity.Paper62

private abbrev Dir (d : ℕ) := sphere (0 : Space d) 1

private theorem last_two_directions {d : ℕ} (hd : 3 ≤ d) (y : Space d) {b r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    ((uniformDirection d).prod (uniformDirection d))
      {p : Dir d × Dir d | dist (r • p.2.1) (y-b • p.1.1) ≤ s} ≤
      ENNReal.ofReal ((2*s/r)^(d-1)) *
        uniformDirection d {θ | dist (b • θ.1) y ∈ Icc (r-s) (r+s)} := by
  let := uniformDirection_probability (d := d) (by omega)
  let S := {θ : Dir d | dist (b • θ.1) y ∈ Icc (r-s) (r+s)}
  have hm : MeasurableSet S := measurableSet_Icc.preimage (by fun_prop)
  rw [Measure.prod_apply (measurableSet_le (by fun_prop) measurable_const),
    ← lintegral_indicator_const hm]
  apply lintegral_mono
  intro θ
  by_cases hθ : θ ∈ S
  · rw [indicator_of_mem hθ]
    exact uniformDirection_cap (d := d) (by omega) (y-b • θ.1) hr hs
  · rw [indicator_of_notMem hθ]
    apply le_of_eq
    apply measure_mono_null _ (measure_empty : uniformDirection d ∅ = 0)
    intro φ hφ
    apply hθ
    change dist (r • φ.1) (y-b • θ.1) ≤ s at hφ
    rw [dist_eq_norm] at hφ
    have h := (abs_norm_sub_norm_le (r • φ.1) (y-b • θ.1)).trans hφ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, show ‖φ.1‖ = 1 by simp, mul_one] at h
    rw [abs_le] at h
    change r-s ≤ dist (b • θ.1) y ∧ dist (b • θ.1) y ≤ r+s
    rw [dist_comm, dist_eq_norm]
    constructor <;> linarith

private theorem three_direction_integral {d : ℕ} (hd : 3 ≤ d) (x : Space d) {a b r u s : ℝ}
    (hu : 0 < u) (ha : u ≤ a) (hb : u ≤ b) (hr : u ≤ r) (hs : 0 < s) (hsu : s ≤ u) :
    (∫⁻ θ : Dir d, ((uniformDirection d).prod (uniformDirection d))
      {p : Dir d × Dir d | dist (r • p.2.1) (x-a • θ.1-b • p.1.1) ≤ s} ∂uniformDirection d) ≤
      ENNReal.ofReal ((4*s/u)^d) := by
  let := uniformDirection_probability (d := d) (by omega)
  let μ := uniformDirection d
  let S := {p : Dir d × Dir d | dist (b • p.2.1) (x-a • p.1.1) ∈ Icc (r-s) (r+s)}
  let f := fun θ : Dir d => μ.real (Prod.mk θ ⁻¹' S)
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by fun_prop)
  have hf : Measurable f := (measurable_measure_prodMk_left (ν := μ) hS).ennreal_toReal
  have ha₀ := hu.trans_le ha
  have hb₀ := hu.trans_le hb
  have hr₀ := hu.trans_le hr
  let L := (2*r*s/b) * 2^(d-2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hprod (θ : Dir d) : f θ * dist (a • θ.1) x ≤ L := by
    have h := uniformDirection_shell hd (x-a • θ.1) hb₀ (hsu.trans hr)
    have ht := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at ht
    simpa [f, μ, S, L, Measure.real, dist_comm (a • θ.1) x, dist_eq_norm] using ht
  have hI := uniformDirection_integral_of_mul_dist_le hd x ha₀ hL f hf
    (fun _ => ENNReal.toReal_nonneg) hprod
  have hn : d-2+2 = d := by omega
  have hn' : d-2+1 = d-1 := by omega
  have hscale : (2*s/r)^(d-1) * (4*L/a) ≤ (4*s/u)^d := by
    calc
      _ = (2*s/r)^(d-2) * (16*(s/b)*(s/a)) * 2^(d-2) := by
        rw [← hn', pow_succ]; dsimp [L]; field_simp; ring
      _ ≤ (2*s/u)^(d-2) * (16*(s/u)*(s/u)) * 2^(d-2) := by gcongr
      _ = (4*s/u)^d := by
        conv_rhs => rw [← hn, pow_add, show 4*s/u = (2*s/u)*2 by ring, mul_pow]
        ring
  calc
    _ ≤ ∫⁻ θ, ENNReal.ofReal ((2*s/r)^(d-1)) * ENNReal.ofReal (f θ) ∂μ := by
      apply lintegral_mono
      intro θ
      change _ ≤ ENNReal.ofReal ((2*s/r)^(d-1)) * ENNReal.ofReal (f θ)
      rw [show ENNReal.ofReal (f θ) = μ (Prod.mk θ ⁻¹' S) from
        ENNReal.ofReal_toReal (measure_ne_top μ (Prod.mk θ ⁻¹' S))]
      exact last_two_directions (b := b) hd (x-a • θ.1) hr₀ hs
    _ = _ := lintegral_const_mul _ hf.ennreal_ofReal
    _ ≤ ENNReal.ofReal ((2*s/r)^(d-1)) * ENNReal.ofReal (4*L/a) := mul_le_mul_right hI _
    _ ≤ _ := by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hscale

/-- Equation (2.4). The same absolute constant works for every center,
dimension, ball radius and choice of four lengths bounded below by `u`. -/
theorem four_direction_smallBall {d : ℕ} (hd : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Fin 4 → Ω → sphere (0 : Space d) 1)
    (hm : ∀ i, Measurable (U i)) (hi : iIndepFun U P)
    (hU : ∀ i, P.map (U i) = uniformDirection d) (ρ : Fin 4 → ℝ)
    {u s : ℝ} (hu : 0 < u) (hρ : ∀ i, u ≤ ρ i) (hs : 0 ≤ s) (x : Space d) :
    P {ω | (∑ i, ρ i • (U i ω).1) ∈ ball x s} ≤ ENNReal.ofReal ((4*s/u)^d) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  by_cases hsu : s ≤ u
  · let := uniformDirection_probability (d := d) (by omega)
    let μ := uniformDirection d
    let V := fun ω => ((U 0 ω,U 1 ω),(U 2 ω,U 3 ω))
    have hV : Measurable V := ((hm 0).prodMk (hm 1)).prodMk ((hm 2).prodMk (hm 3))
    have hpair (i j : Fin 4) (hij : i ≠ j) :
        P.map (fun ω => (U i ω,U j ω)) = μ.prod μ := by
      rw [(hi.indepFun hij).map_prod_eq_prod_map_map (hm i).aemeasurable (hm j).aemeasurable,
        hU, hU]
    have hv : P.map V = (μ.prod μ).prod (μ.prod μ) := by
      exact ((hi.indepFun_prodMk_prodMk hm 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        ).map_prod_eq_prod_map_map ((hm 0).prodMk (hm 1)).aemeasurable
          ((hm 2).prodMk (hm 3)).aemeasurable).trans
            (congrArg₂ Measure.prod (hpair 0 1 (by decide)) (hpair 2 3 (by decide)))
    let E := {p : (Dir d × Dir d) × (Dir d × Dir d) |
      dist (ρ 3 • p.2.2.1) (x-ρ 0 • p.1.1.1-ρ 1 • p.1.2.1-ρ 2 • p.2.1.1) ≤ s}
    have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
    have hsub : {ω | (∑ i, ρ i • (U i ω).1) ∈ ball x s} ⊆ V ⁻¹' E := by
      intro ω hω
      change dist (ρ 3 • (U 3 ω).1) (x-ρ 0 • (U 0 ω).1-ρ 1 • (U 1 ω).1-ρ 2 • (U 2 ω).1) ≤ s
      apply le_of_lt
      change dist (∑ i, ρ i • (U i ω).1) x < s at hω
      rw [dist_eq_norm, Fin.sum_univ_four] at hω
      rw [dist_eq_norm, show ρ 3 • (U 3 ω).1 -
        (x-ρ 0 • (U 0 ω).1-ρ 1 • (U 1 ω).1-ρ 2 • (U 2 ω).1) =
        ρ 0 • (U 0 ω).1 + ρ 1 • (U 1 ω).1 + ρ 2 • (U 2 ω).1 + ρ 3 • (U 3 ω).1 - x by abel]
      exact hω
    apply (measure_mono hsub).trans
    rw [← Measure.map_apply hV hE, hv, Measure.prod_apply hE,
      lintegral_prod _ (measurable_measure_prodMk_left hE).aemeasurable]
    calc
      _ ≤ ∫⁻ _ : Dir d, ENNReal.ofReal ((4*s/u)^d) ∂μ :=
        lintegral_mono fun θ => three_direction_integral (by omega) (x-ρ 0 • θ.1)
          hu (hρ 1) (hρ 2) (hρ 3) hs hsu
      _ = _ := by simp [μ]
  · apply prob_le_one.trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply one_le_pow₀
    rw [le_div_iff₀ hu]
    linarith

end Capacity.Paper62
