import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Tactic

/-! Brownian restart, derived from the finite-dimensional Gaussian laws.

This file supplies the stopping-time ingredient of the one-dimensional strip
argument in Lemma 5. No restart property is postulated for the cleaner or for
Brownian motion. `brownianPast` is exactly the sigma-algebra of observations
through the indicated deterministic time.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace Capacity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A coordinate-measurable Brownian motion has an indistinguishable
version continuous on every sample path. This removes exceptional paths
before applying a pathwise closed-set hitting-time argument. -/
theorem brownian_continuous_version
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) :
    ∃ C : ℝ≥0 → Ω → ℝ, IsBrownianReal C P ∧
      (∀ t, Measurable (C t)) ∧ (∀ ω, Continuous (fun t ↦ C t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, C t ω = B t ω := by
  classical
  obtain ⟨N, hsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hB.cont)
  let C : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else B t ω
  have hCm t : Measurable (C t) := Measurable.ite hNm measurable_const (hBm t)
  have hCc ω : Continuous (fun t ↦ C t ω) := by
    by_cases hω : ω ∈ N
    · simpa only [C, if_pos hω] using (continuous_const : Continuous (fun _ : ℝ≥0 ↦ (0 : ℝ)))
    · have hgood : Continuous (fun t ↦ B t ω) := by
        by_contra hn
        exact hω (hsub hn)
      simpa only [C, if_neg hω] using hgood
  have heq : ∀ᵐ ω ∂P, ∀ t, C t ω = B t ω := by
    filter_upwards [compl_mem_ae_iff.mpr hNzero] with ω hω t
    exact if_neg hω
  refine ⟨C, ⟨?_, ae_of_all _ hCc⟩, hCm, hCc, heq⟩
  exact hB.toIsPreBrownianReal.congr fun t ↦ heq.mono fun ω hω ↦ (hω t).symm

/-- The raw past, including the observation at time `t`. -/
@[instance_reducible] def brownianPast (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (s : Iic t) ↦ B s ω) inferInstance

theorem brownianPast_le (hBm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    brownianPast B t ≤ mΩ :=
  Measurable.comap_le (measurable_pi_lambda _ fun s ↦ hBm s)

omit mΩ in
theorem brownianPast_mono {s t : ℝ≥0} (hst : s ≤ t) :
    brownianPast B s ≤ brownianPast B t := by
  let r : (Iic t → ℝ) → (Iic s → ℝ) := fun f u ↦ f ⟨u, u.2.trans hst⟩
  have hr : Measurable r := measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _
  have h := MeasurableSpace.comap_mono (g := fun ω (u : Iic t) ↦ B u ω) hr.comap_le
  simpa only [MeasurableSpace.comap_comp, brownianPast, r, Function.comp_def] using h

/-- Deterministic-time restart on a past event, in the test-function form
needed to pass to a stopping time. -/
theorem brownian_restart_integral_deterministic
    (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[brownianPast B t] A)
    (I : Finset ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω in A, f (fun s ↦ B (t + s) ω - B t ω) ∂P) =
      P.real A * ∫ ω, f (fun s : I ↦ B s ω) ∂P := by
  have hind := (hB.indepFun_shift t).comp
    (measurable_pi_lambda _ fun s : I ↦ measurable_pi_apply (s : ℝ≥0)) measurable_id
  have hi := (IndepFun_iff_Indep _ _ _).mp hind.symm
  have hint := hi.setIntegral_eq_mul (brownianPast_le hBm t)
    (f := f) (by fun_prop) hA f.continuous.aestronglyMeasurable
  change (∫ ω in A, f (fun s ↦ B (t + s) ω - B t ω) ∂P) =
    P.real A * ∫ ω, f (fun s : I ↦ B (t + s) ω - B t ω) ∂P at hint
  rw [hint]
  congr 1
  exact (((hB.shift t).hasLaw I).integral_comp f.continuous.aestronglyMeasurable).trans
    ((hB.hasLaw I).integral_comp f.continuous.aestronglyMeasurable).symm

/-- Countable deterministic splitting. Each cell must be known at its own
split time; this is the ordinary stopping-time condition on the cells. -/
theorem brownian_restart_integral_countable
    (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (index : Ω → ℕ) (time : ℕ → ℝ≥0) {A : Set Ω}
    (hcells : ∀ j, MeasurableSet[brownianPast B (time j)] (A ∩ {ω | index ω = j}))
    (I : Finset ℝ≥0) (f : (I → ℝ) →ᵇ ℝ)
    (hmeas : Measurable (fun ω ↦ f (fun s : I ↦
      B (time (index ω) + s) ω - B (time (index ω)) ω))) :
    (∫ ω in A, f (fun s : I ↦
      B (time (index ω) + s) ω - B (time (index ω)) ω) ∂P) =
      P.real A * ∫ ω, f (fun s : I ↦ B s ω) ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let C := ∫ ω, f (fun s : I ↦ B s ω) ∂P
  have hcellm j : MeasurableSet (A ∩ {ω | index ω = j}) :=
    brownianPast_le hBm (time j) _ (hcells j)
  have hcover : (⋃ j, A ∩ {ω | index ω = j}) = A := by ext; simp
  have hdis : Pairwise (Disjoint on fun j ↦ A ∩ {ω | index ω = j}) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro ω ⟨_, hi⟩ ⟨_, hj⟩
    exact hij (hi.symm.trans hj)
  have hint : Integrable (fun ω ↦ f (fun s : I ↦
      B (time (index ω) + s) ω - B (time (index ω)) ω)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
  have hsplit := integral_iUnion hcellm hdis hint.integrableOn
  have hconst := integral_iUnion hcellm hdis
    ((integrable_const C : Integrable (fun _ : Ω ↦ C) P).integrableOn)
  rw [hcover] at hsplit hconst
  rw [hsplit, ← smul_eq_mul, ← setIntegral_const, hconst]
  apply tsum_congr
  intro j
  calc
    _ = ∫ ω in A ∩ {ω | index ω = j},
        f (fun s : I ↦ B (time j + s) ω - B (time j) ω) ∂P := by
      apply setIntegral_congr_fun (hcellm j)
      intro ω hω
      have heq : index ω = j := hω.2
      dsimp only
      rw [heq]
    _ = _ := by
      rw [brownian_restart_integral_deterministic hB hBm (time j) (hcells j),
        setIntegral_const, smul_eq_mul]

private def gridTime (n j : ℕ) : ℝ≥0 := j / (n + 1)

private def gridIndex (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℕ :=
  ⌈τ ω * (n + 1)⌉₊

omit mΩ in
private theorem gridIndex_le_iff (τ : Ω → ℝ≥0) (n j : ℕ) (ω : Ω) :
    gridIndex τ n ω ≤ j ↔ τ ω ≤ gridTime n j := by
  simp only [gridIndex, gridTime, Nat.ceil_le]
  exact (le_div_iff₀ (by positivity : (0 : ℝ≥0) < n + 1)).symm

omit mΩ in
private theorem gridTime_tendsto (τ : Ω → ℝ≥0) (ω : Ω) :
    Tendsto (fun n ↦ gridTime n (gridIndex τ n ω)) atTop (𝓝 (τ ω)) := by
  apply NNReal.tendsto_coe.mp
  have hlo n : (τ ω : ℝ) ≤ (gridTime n (gridIndex τ n ω) : ℝ) := by
    exact_mod_cast (gridIndex_le_iff τ n (gridIndex τ n ω) ω).mp le_rfl
  have hhi n : (gridTime n (gridIndex τ n ω) : ℝ) ≤ (τ ω : ℝ) + 1 / (n + 1) := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ≥0) ≤ τ ω * (n + 1) from zero_le)
    have h' : (gridIndex τ n ω : ℝ) < (τ ω : ℝ) * (n + 1) + 1 := by
      dsimp only [gridIndex]
      exact_mod_cast h
    simp only [gridTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    nlinarith
  have hu : Tendsto (fun n : ℕ ↦ (τ ω : ℝ) + 1 / (n + 1)) atTop (𝓝 (τ ω : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu hlo hhi

omit mΩ in
private theorem grid_cells_past (τ : Ω → ℝ≥0) {A : Set Ω}
    (hτ : ∀ t, MeasurableSet[brownianPast B t] {ω | τ ω ≤ t})
    (hA : ∀ t, MeasurableSet[brownianPast B t] (A ∩ {ω | τ ω ≤ t}))
    (n j : ℕ) :
    MeasurableSet[brownianPast B (gridTime n j)] (A ∩ {ω | gridIndex τ n ω = j}) := by
  cases j with
  | zero => simpa only [← gridIndex_le_iff, Nat.le_zero] using hA (gridTime n 0)
  | succ j =>
      have hmono : gridTime n j ≤ gridTime n (j + 1) := by
        dsimp only [gridTime]
        gcongr
        exact_mod_cast Nat.le_succ j
      have hh := (hA (gridTime n (j + 1))).diff
        ((brownianPast_mono hmono) _ (hτ (gridTime n j)))
      convert hh using 1
      ext ω
      change (ω ∈ A ∧ gridIndex τ n ω = j + 1) ↔
        ((ω ∈ A ∧ τ ω ≤ gridTime n (j + 1)) ∧ ¬τ ω ≤ gridTime n j)
      rw [← gridIndex_le_iff τ n (j + 1) ω, ← gridIndex_le_iff τ n j ω]
      have hnum (k j : ℕ) : k = j + 1 ↔ k ≤ j + 1 ∧ ¬k ≤ j := by omega
      rw [hnum]
      tauto

/-- Strong restart in integral form at any finite stopping time. The event
condition on `A` says that `A` is known at the stopping time. Joint
measurability and almost-sure path continuity are the regularity conditions
on the Brownian version; no probability estimate or Markov property is a
hypothesis. The stopping time need not have a deterministic bound. -/
theorem brownian_restart_integral_stopping
    (hB : IsBrownianReal B P) (hjoint : Measurable (Function.uncurry B))
    (τ : Ω → ℝ≥0)
    (hτ : ∀ t, MeasurableSet[brownianPast B t] {ω | τ ω ≤ t})
    {A : Set Ω}
    (hA : ∀ t, MeasurableSet[brownianPast B t] (A ∩ {ω | τ ω ≤ t}))
    (I : Finset ℝ≥0) (f : (I → ℝ) →ᵇ ℝ) :
    (∫ ω in A, f (fun s : I ↦ B (τ ω + s) ω - B (τ ω) ω) ∂P) =
      P.real A * ∫ ω, f (fun s : I ↦ B s ω) ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hBm (t : ℝ≥0) : Measurable (B t) :=
    hjoint.comp (measurable_const.prodMk measurable_id)
  have hτm : Measurable τ := measurable_of_Iic fun t ↦ brownianPast_le hBm t _ (hτ t)
  have hgridm n : Measurable (fun ω ↦ gridTime n (gridIndex τ n ω)) := by
    have hc : Measurable (fun j : ℕ ↦ (j : ℝ≥0)) := measurable_from_nat
    exact (hc.comp (Nat.measurable_ceil.comp
      (hτm.mul_const (n + 1)))).div_const (n + 1)
  have htestm (T : Ω → ℝ≥0) (hT : Measurable T) :
      Measurable (fun ω ↦ f (fun s : I ↦ B (T ω + s) ω - B (T ω) ω)) := by
    apply f.continuous.measurable.comp
    apply measurable_pi_lambda
    intro s
    exact (hjoint.comp ((hT.add_const (s : ℝ≥0)).prodMk measurable_id)).sub
      (hjoint.comp (hT.prodMk measurable_id))
  have hstep n := brownian_restart_integral_countable hB.toIsPreBrownianReal hBm
    (gridIndex τ n) (gridTime n) (grid_cells_past τ hτ hA n) I f
    (htestm _ (hgridm n))
  have hlim := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
    (fun _ : Ω ↦ ‖f‖)
    (fun n ↦ (htestm _ (hgridm n)).aestronglyMeasurable)
    (integrable_const _)
    (fun _ ↦ ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
    (show ∀ᵐ ω ∂P.restrict A, Tendsto
      (fun n ↦ f (fun s : I ↦ B (gridTime n (gridIndex τ n ω) + s) ω -
        B (gridTime n (gridIndex τ n ω)) ω)) atTop
      (𝓝 (f (fun s : I ↦ B (τ ω + s) ω - B (τ ω) ω))) from by
      filter_upwards [ae_restrict_of_ae hB.cont] with ω hcont
      apply f.continuous.continuousAt.tendsto.comp
      apply tendsto_pi_nhds.mpr
      intro s
      exact ((hcont.tendsto _).comp ((gridTime_tendsto τ ω).add_const (s : ℝ≥0))).sub
        ((hcont.tendsto _).comp (gridTime_tendsto τ ω)))
  apply tendsto_nhds_unique hlim
  simpa only [hstep] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ ↦ P.real A * ∫ ω, f (fun s : I ↦ B s ω) ∂P)
      atTop (𝓝 (P.real A * ∫ ω, f (fun s : I ↦ B s ω) ∂P)))

/-- The conditional finite-dimensional restart law, stated as an equality
of finite measures. It remains meaningful when the past event has
probability zero; no division by that probability is needed. -/
theorem brownian_restart_hasLaw_restrict
    (hB : IsBrownianReal B P) (hjoint : Measurable (Function.uncurry B))
    (τ : Ω → ℝ≥0)
    (hτ : ∀ t, MeasurableSet[brownianPast B t] {ω | τ ω ≤ t})
    {A : Set Ω}
    (hA : ∀ t, MeasurableSet[brownianPast B t] (A ∩ {ω | τ ω ≤ t}))
    (I : Finset ℝ≥0) :
    HasLaw (fun ω (s : I) ↦ B (τ ω + s) ω - B (τ ω) ω)
      ((P A) • BrownianReal.projectiveFamily I) (P.restrict A) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hBm (t : ℝ≥0) : Measurable (B t) := hjoint.of_uncurry_left
  have hτm : Measurable τ := measurable_of_Iic fun t ↦ brownianPast_le hBm t _ (hτ t)
  have hm : Measurable (fun ω (s : I) ↦ B (τ ω + s) ω - B (τ ω) ω) :=
    measurable_pi_lambda _ fun s ↦
      (hjoint.comp ((hτm.add_const (s : ℝ≥0)).prodMk measurable_id)).sub
        (hjoint.comp (hτm.prodMk measurable_id))
  refine ⟨hm.aemeasurable, ?_⟩
  have : IsFiniteMeasure ((P A) • BrownianReal.projectiveFamily I) :=
    ⟨by simp [measure_lt_top]⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_measure, smul_eq_mul]
  exact (brownian_restart_integral_stopping hB hjoint τ hτ hA I f).trans
    (congrArg (fun x ↦ P.real A * x)
      ((hB.hasLaw I).integral_comp f.continuous.aestronglyMeasurable))

/-- The process restarted at a finite stopping time is Brownian. -/
theorem brownian_restart_isBrownian
    (hB : IsBrownianReal B P) (hjoint : Measurable (Function.uncurry B))
    (τ : Ω → ℝ≥0)
    (hτ : ∀ t, MeasurableSet[brownianPast B t] {ω | τ ω ≤ t}) :
    IsBrownianReal (fun s ω ↦ B (τ ω + s) ω - B (τ ω) ω) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨⟨fun I ↦ ?_⟩, ?_⟩
  · simpa only [Finset.restrict_def, measure_univ, one_smul, Measure.restrict_univ]
      using brownian_restart_hasLaw_restrict hB hjoint τ hτ
      (A := univ) (fun t ↦ by simpa using hτ t) I
  · filter_upwards [hB.cont] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const

private theorem measurable_stopping_event
    (hBm : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0) {A : Set Ω}
    (hA : ∀ t, MeasurableSet[brownianPast B t] (A ∩ {ω | τ ω ≤ t})) :
    MeasurableSet A := by
  have hcover : (⋃ n : ℕ, A ∩ {ω | τ ω ≤ (n : ℝ≥0)}) = A := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hω, _⟩
      exact hω
    · intro hω
      exact ⟨⌈τ ω⌉₊, hω, Nat.le_ceil _⟩
  rw [← hcover]
  exact MeasurableSet.iUnion fun n ↦ brownianPast_le hBm n _ (hA n)

/-- Strong Markov independence from every event known at the finite
stopping time, for the entire future process. -/
theorem brownian_restart_indep_stopping_event
    (hB : IsBrownianReal B P) (hjoint : Measurable (Function.uncurry B))
    (τ : Ω → ℝ≥0)
    (hτ : ∀ t, MeasurableSet[brownianPast B t] {ω | τ ω ≤ t})
    {A : Set Ω}
    (hA : ∀ t, MeasurableSet[brownianPast B t] (A ∩ {ω | τ ω ≤ t})) :
    IndepFun (A.indicator (1 : Ω → ℝ))
      (fun ω s ↦ B (τ ω + s) ω - B (τ ω) ω) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hBm (t : ℝ≥0) : Measurable (B t) := hjoint.of_uncurry_left
  have hr := brownian_restart_isBrownian hB hjoint τ hτ
  apply indicator_indepFun_process_of_bcf
    (measurable_stopping_event hBm τ hA).nullMeasurableSet hr.toIsPreBrownianReal.aemeasurable
  intro I f
  calc
    _ = P.real A * ∫ ω, f (fun s : I ↦ B s ω) ∂P :=
      brownian_restart_integral_stopping hB hjoint τ hτ hA I f
    _ = _ := by
      congr 1
      exact ((hB.hasLaw I).integral_comp f.continuous.aestronglyMeasurable).trans
        ((hr.hasLaw I).integral_comp f.continuous.aestronglyMeasurable).symm

/-- Optional stopping for a real continuous martingale at a bounded,
finite stopping time. Uniform integrability is derived by writing every
rounded stopped value as a conditional expectation of one fixed terminal
value. It is not an additional hypothesis. -/
theorem continuous_martingale_bounded_optional
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (N : ℕ) (hbound : ∀ ω, τ ω ≤ (N : ℝ≥0)) :
    Integrable (fun ω ↦ M (τ ω) ω) P ∧
      (∫ ω, M (τ ω) ω ∂P) = ∫ ω, M 0 ω ∂P := by
  have hgridmono n : Monotone (gridTime n) := by
    intro i j hij
    dsimp only [gridTime]
    gcongr
  let G (n : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j ↦ F (gridTime n j), fun _ _ h ↦ F.mono (hgridmono n h), fun j ↦ F.le _⟩
  have hMg n : Martingale (fun j ↦ M (gridTime n j)) (G n) P :=
    ⟨fun j ↦ hM.stronglyAdapted _, fun i j hij ↦ hM.2 _ _ (hgridmono n hij)⟩
  have hstop n : IsStoppingTime (G n) (fun ω ↦ (gridIndex τ n ω : WithTop ℕ)) := by
    intro j
    convert hτ (gridTime n j) using 1
    ext ω
    simp only [Set.mem_ofPred_eq, ← WithTop.coe_natCast, Nat.cast_id,
      WithTop.coe_le_coe]
    exact gridIndex_le_iff τ n j ω
  have hstopbound n : ∀ ω, (gridIndex τ n ω : WithTop ℕ) ≤ ((n + 1) * N : ℕ) := by
    intro ω
    norm_cast
    rw [gridIndex, Nat.ceil_le]
    have h := mul_le_mul_of_nonneg_right (hbound ω) (show (0 : ℝ≥0) ≤ n + 1 from zero_le)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm] using h
  have hend n : gridTime n ((n + 1) * N) = (N : ℝ≥0) := by
    dsimp only [gridTime]
    push_cast
    have hn : (n : ℝ≥0) + 1 ≠ 0 := by positivity
    field_simp
  have hopt n : (fun ω ↦ M (gridTime n (gridIndex τ n ω)) ω) =ᵐ[P]
      P[M N | (hstop n).measurableSpace] := by
    have h := (hMg n).stoppedValue_ae_eq_condExp_of_le_const (hstop n) (hstopbound n)
    change (fun ω ↦ M (gridTime n (gridIndex τ n ω)) ω) =ᵐ[P]
      P[M (gridTime n ((n + 1) * N)) | (hstop n).measurableSpace] at h
    simpa only [hend] using h
  have hUI : UniformIntegrable (fun n ω ↦ M (gridTime n (gridIndex τ n ω)) ω) 1 P :=
    ((hM.integrable (N : ℝ≥0)).uniformIntegrable_condExp
      (fun n ↦ (hstop n).measurableSpace_le)).ae_eq (fun n ↦ (hopt n).symm)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M (gridTime n (gridIndex τ n ω)) ω)
      atTop (𝓝 (M (τ ω) ω)) := by
    filter_upwards [hcont] with ω hω
    exact (hω.tendsto _).comp (gridTime_tendsto τ ω)
  have hLp := hUI.memLp_of_ae_tendsto hlim
  have hL1 := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    ENNReal.one_ne_top hUI.1 hLp hUI.2.1 hlim
  have hintlim := tendsto_integral_of_L1' _ hLp.1
    (Eventually.of_forall fun n ↦ memLp_one_iff_integrable.mp (hUI.memLp n)) hL1
  refine ⟨memLp_one_iff_integrable.mp hLp, ?_⟩
  have heq n : (∫ ω, M (gridTime n (gridIndex τ n ω)) ω ∂P) = ∫ ω, M N ω ∂P :=
    (integral_congr_ae (hopt n)).trans (integral_condExp (hstop n).measurableSpace_le)
  have hMN : (∫ ω, M N ω ∂P) = ∫ ω, M 0 ω ∂P := by
    simpa using (hM.setIntegral_eq (show (0 : ℝ≥0) ≤ N from zero_le) MeasurableSet.univ).symm
  apply tendsto_nhds_unique hintlim
  simpa only [heq, hMN] using (tendsto_const_nhds :
    Tendsto (fun _ : ℕ ↦ ∫ ω, M 0 ω ∂P) atTop (𝓝 (∫ ω, M 0 ω ∂P)))

end Capacity
