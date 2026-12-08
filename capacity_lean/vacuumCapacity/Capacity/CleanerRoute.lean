import Capacity.BrownianRobustRoute
import Capacity.CleanerExpandingBall
import Capacity.RouteDiscrepancyMargins

/-! The macroscopic route for an actual fresh cleaner law, derived from the
stated Brownian comparison. No conditional route or access estimate is assumed.
The event retains slack for two subsequent concatenation discrepancies. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal
namespace Capacity
universe u

def freshCleanerRoute {d : ℕ} (center : Space d) (r R : ℝ) (H : ℕ) : Set (Path d) :=
  {v | (∀ n : ℕ, 30 * r ^ 2 ≤ (n : ℝ) → n ≤ H →
      10 * (if n ≤ ⌊r ^ (5 / 2 : ℝ)⌋₊ then r else (n : ℝ) ^ (2 / 5 : ℝ)) <
        dist (v n) center) ∧
    (∀ n : ℕ, R ^ 2 / 2 ≤ (n : ℝ) → n ≤ H → ‖v n‖ ≤ 9 * R / 16)}

theorem measurableSet_freshCleanerRoute {d : ℕ} (center : Space d)
    (r R : ℝ) (H : ℕ) : MeasurableSet (freshCleanerRoute center r R H) := by
  unfold freshCleanerRoute
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun n : ℕ ↦ MeasurableSet.iInter fun _ : 30 * r ^ 2 ≤ (n : ℝ) ↦
      MeasurableSet.iInter fun _ : n ≤ H ↦ measurableSet_lt measurable_const
        ((measurable_pi_apply n).dist measurable_const)
  · exact MeasurableSet.iInter fun n : ℕ ↦ MeasurableSet.iInter fun _ : R ^ 2 / 2 ≤ (n : ℝ) ↦
      MeasurableSet.iInter fun _ : n ≤ H ↦ measurableSet_le
        (measurable_pi_apply n).norm measurable_const

theorem brownian_cleaner_route_lower
    {d : ℕ} (p : Parameters d) {law : Parameters.FreshLaw d}
    {H a : ℕ} {Cb cb varianceLo varianceHi : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H p.xi Cb cb varianceLo varianceHi)
    (hCb : 0 ≤ Cb) (hvLo : 0 < varianceLo)
    (hd : brownianRouteDimension (Real.sqrt varianceLo) (Real.sqrt varianceHi) ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) (hrR : p.r * (d : ℝ) ≤ p.R)
    (ha : 1 ≤ a) (haH : a ≤ H) (har : (a : ℝ) ≤ p.r ^ 2)
    (start center : Space d) (hcenter : ‖center‖ ≤ p.R)
    (hstart : ‖center - start‖ ≤ 2 * p.r) (hH : (H : ℝ) ≤ 2 * p.R ^ 2) :
    Real.exp (-brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) * (d : ℝ) ^ 2) / 2 -
        Cb * Real.exp (-cb * Real.log (a : ℝ) ^ 2) ≤
      (law start).real (freshCleanerRoute center p.r p.R H) := by
  obtain ⟨q, hvarlo, hvarhi, hbad⟩ := hBrownian start a ha haH
  let := q.probability
  have hdlarge : 3000000 ≤ d := (le_max_left _ _).trans hd
  obtain ⟨hr, hrR', hR⟩ := route_strong_scale_outer_radius (by omega : 64 ≤ d) hscale hrR
  have hσlo : 0 < Real.sqrt varianceLo := Real.sqrt_pos.mpr hvLo
  have hσlower : Real.sqrt varianceLo ≤ q.σ := by
    nlinarith [q.sigma_pos, Real.sq_sqrt hvLo.le]
  have hvHi : 0 ≤ varianceHi := (sq_nonneg q.σ).trans hvarhi
  have hσupper : q.σ ≤ Real.sqrt varianceHi := by
    nlinarith [q.sigma_pos, Real.sq_sqrt hvHi, Real.sqrt_nonneg varianceHi]
  let E := brownianRobustRoute q.B q.σ start center p.r p.R H
  let F := q.bad H (fun s ↦ ((a : ℝ) + s) ^ (1 / 3 + 5 * p.xi))
  have hE := euclidean_brownian_robust_route_uniform hσlo hσlower hσupper hd
    q.gaussian q.mean q.covariance q.continuous_paths q.brownian_measurable
    hscale hrR start center hcenter hstart H hH
  have hF : q.μ.real F ≤ Cb * Real.exp (-cb * Real.log (a : ℝ) ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    simpa only [F, Measure.real, ENNReal.toReal_ofReal (mul_nonneg hCb (Real.exp_pos _).le)] using h
  have hsub : E \ F ⊆ q.W ⁻¹' freshCleanerRoute center p.r p.R H := by
    rintro ω ⟨hroute, hf⟩
    have hclose (n : ℕ) (hn : n ≤ H) :
        dist (q.W ω n) (start + q.σ • q.B n ω) ≤
          ((a : ℝ) + n) ^ (1 / 3 + 5 * p.xi) :=
      le_of_not_gt (fun hh ↦ hf ⟨n, hn, hh⟩)
    refine ⟨?_, ?_⟩
    · intro n hn hnH
      have hfar := hroute.1 n hn hnH
      have hmargin := p.route_brownian_exclusion_margin (by omega) hr
        (show (0 : ℝ) ≤ a by positivity) har n
      have htriangle := dist_triangle (start + q.σ • q.B n ω) (q.W ω n) center
      rw [dist_comm (start + q.σ • q.B n ω) (q.W ω n)] at htriangle
      have hc := hclose n hnH
      split_ifs at hfar hmargin ⊢ <;> linarith
    · intro n hn hnH
      have hin := hroute.2 n hn hnH
      obtain ⟨hα0, hα, _, _⟩ := p.local_exclusion_error_exponents (by omega)
      have hnmax : (n : ℝ) ≤ 2 * p.R ^ 2 :=
        (by exact_mod_cast hnH : (n : ℝ) ≤ H).trans hH
      have herr := route_inner_discrepancy_bound hr hrR' hR
        (show (0 : ℝ) ≤ a by positivity) (show (a : ℝ) ≤ 2 * p.r ^ 2 by nlinarith [sq_nonneg p.r])
        (show (0 : ℝ) ≤ n by positivity) hnmax hα0 hα
      have ht := dist_triangle (q.W ω n) (start + q.σ • q.B n ω) 0
      simp only [dist_zero_right] at ht
      have hc := hclose n hnH
      linarith
  calc
    _ ≤ q.μ.real E - q.μ.real F := sub_le_sub hE hF
    _ ≤ q.μ.real (E \ F) := le_measureReal_sdiff
    _ ≤ q.μ.real (q.W ⁻¹' freshCleanerRoute center p.r p.R H) :=
      ENNReal.toReal_mono (measure_ne_top q.μ _) (measure_mono hsub)
    _ = _ := q.actual_law.measureReal_eq (measurableSet_freshCleanerRoute center p.r p.R H)

def cleanerRouteDimension (Cb cb varianceLo varianceHi : ℝ) : ℕ :=
  max (brownianRouteDimension (Real.sqrt varianceLo) (Real.sqrt varianceHi))
    (max ⌈Real.log Cb⌉₊ ⌈2 / cb⌉₊)

/-- A uniform fresh-law route. The stated Brownian comparison is the only
stochastic hypothesis. The split floor(r²) lies within the original horizon. -/
theorem brownian_cleaner_route_uniform
    {d : ℕ} (p : Parameters d) {law : Parameters.FreshLaw d}
    {H : ℕ} {Cb cb varianceLo varianceHi : ℝ}
    (hBrownian : BrownianCleanerEstimate.{u} law H p.xi Cb cb varianceLo varianceHi)
    (hCb : 0 < Cb) (hcb : 0 < cb) (hvLo : 0 < varianceLo)
    (hd : cleanerRouteDimension Cb cb varianceLo varianceHi ≤ d)
    (hscale : Real.exp ((d : ℝ) ^ 5) ≤ p.r) (hrR : p.r * (d : ℝ) ≤ p.R)
    (hHmin : ⌊p.r ^ 2⌋₊ ≤ H)
    (start center : Space d) (hcenter : ‖center‖ ≤ p.R)
    (hstart : ‖center - start‖ ≤ 2 * p.r) (hH : (H : ℝ) ≤ 2 * p.R ^ 2) :
    Real.exp (-brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) * (d : ℝ) ^ 2) / 4 ≤
      (law start).real (freshCleanerRoute center p.r p.R H) := by
  have hdroute : brownianRouteDimension (Real.sqrt varianceLo) (Real.sqrt varianceHi) ≤ d :=
    (le_max_left _ _).trans hd
  have hdlarge : 3000000 ≤ d := (le_max_left _ _).trans hdroute
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hr2 : 2 ≤ p.r := by
    have hp := one_le_pow₀ hd1 (n := 5)
    linarith [Real.add_one_le_exp ((d : ℝ) ^ 5)]
  have ha : 1 ≤ ⌊p.r ^ 2⌋₊ := Nat.le_floor (by norm_num only [Nat.cast_one]; nlinarith)
  have har : (⌊p.r ^ 2⌋₊ : ℝ) ≤ p.r ^ 2 := Nat.floor_le (sq_nonneg _)
  have hrbase : p.r ≤ (⌊p.r ^ 2⌋₊ : ℝ) := by
    have hf := Nat.lt_floor_add_one (p.r ^ 2)
    nlinarith
  have hlogd : Real.log Cb ≤ (d : ℝ) := by
    apply (Nat.le_ceil _).trans
    have h : ⌈Real.log Cb⌉₊ ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
    exact_mod_cast h
  have hCbD : Cb ≤ Real.exp (d : ℝ) := by
    simpa only [Real.exp_log hCb] using Real.exp_le_exp.mpr hlogd
  have hcd : 2 ≤ cb * (d : ℝ) := by
    have h : ⌈2 / cb⌉₊ ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
    have hdiv : 2 / cb ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have hmul := (div_le_iff₀ hcb).mp hdiv
    linarith
  have hcost : brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) + 6 ≤ (d : ℝ) := by
    have h : ⌈brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) + 6⌉₊ ≤ d := by
      unfold brownianRouteDimension at hdroute
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have herr := log_square_error_strong_scale (by omega : 1 ≤ d) hscale hrbase hCbD hcb hcd
  have habs := brownian_confinement_dominates_exit_error (by omega : 1 ≤ d) hcost
  have h := brownian_cleaner_route_lower p hBrownian hCb.le hvLo hdroute hscale hrR
    ha hHmin har start center hcenter hstart hH
  linarith [Real.exp_pos (-brownianRouteCost (Real.sqrt varianceLo) (Real.sqrt varianceHi) * (d : ℝ) ^ 2)]

end Capacity
