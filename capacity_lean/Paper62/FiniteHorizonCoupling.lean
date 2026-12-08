import Paper62.DyadicSlabPasting
import Paper62.DyadicObservation

/-! The finite-horizon approximation of Proposition 2.1(3), constructed
from an input Brownian law on an arbitrary space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace Capacity.Paper62

/-- One joint law of the original walk and standard Brownian motion works
for every observation time 2 ≤ n ≤ 2^L. A Brownian source is supplied. -/
theorem finite_horizon_coupling_of_brownian.{u,v} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → ∀ {Ξ : Type v} [MeasurableSpace Ξ] {P : Measure Ξ}
      {B : ℝ≥0 → Ξ → Space d}, StandardBrownianMotion B P →
      let a := unitVolumeRadius d
      let W := poissonGreedyLaw μ cfg 0
      ∀ L : ℕ, 2^L ≤ baseHorizon α d →
      let β := Real.sqrt ((∫ w, ‖w (2^L)‖^2 ∂W)/(2^L : ℕ))
      ∃ M : Measure (Path d × BrownianTrajectory d), IsProbabilityMeasure M ∧ HasLaw Prod.fst W M ∧
        StandardBrownianMotion (fun t z => z.2 t) M ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 2^L →
        M {z | ∃ j ≤ n, 3000000000000*a*(n : ℝ)^(1/3 : ℝ)*Real.log (2*n)^6 <
            ‖z.1 j-(β/Real.sqrt d) • z.2 (j : ℕ)‖} ≤ .ofReal (6*Real.exp (-(Real.log (2*n))^2)) := by
  obtain ⟨h₀,hp₀,H⟩ := dyadic_pasted_increment_tails.{u,v}
  refine ⟨h₀,hp₀,?_⟩
  intro h₁ hh₁ hh α hα hs
  filter_upwards [H h₁ hh₁ hh α hα hs,eventually_ge_atTop 1] with d hcouple hd
  intro Ω _ μ cfg hp Ξ _ P B hB a W L hN β
  let := hp.completion.isProbabilityMeasure
  let cfg' : NullMeasurableSpace Ω μ → Configuration d := cfg
  let ν := Measure.infinitePi (fun _ : ℕ => μ.completion)
  let Z := (ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d
  let γ := normalizedDiffusion W (2^L)
  obtain ⟨M,mprob,hν,hG,htail⟩ := hcouple hp hB L hN
  let := mprob
  let V := intervalPath cfg' 0
  have mc : Measurable cfg' := hp.configuration_measurable_completion
  have mV : Measurable V := measurable_intervalPath mc _
  have hV : MeasurePreserving V ν W := ⟨mV,(intervalPath_law hp.completion mc hd 0).trans
    (congrFun hp.poissonGreedyLaw_completion 0)⟩
  let π (z : Z) := (V z.1,z.2)
  have mπ : Measurable π := (mV.comp measurable_fst).prodMk measurable_snd
  let M' := M.map π
  have hpath : HasLaw (Prod.snd : Path d × BrownianTrajectory d → _) (M.map Prod.snd) M' :=
    ⟨measurable_snd.aemeasurable,Measure.map_map measurable_snd mπ⟩
  have hBM := standardBrownian_trajectory_law hG (fun z => z.2.continuous)
  refine ⟨M',Measure.isProbabilityMeasure_map mπ.aemeasurable,⟨measurable_fst.aemeasurable,?_⟩,
    hBM.pullback measurable_snd hpath,?_⟩
  · exact (Measure.map_map measurable_fst mπ).trans (hV.comp_hasLaw hν).map_eq
  intro n hn hnL
  let s := Nat.clog 2 n
  let p := 4*Real.log (2*n)^2
  obtain ⟨hsL,hn',hp₂,hlog,hup,hsize,hfail⟩ := dyadic_observation_parameters hn hnL hN
  let E (z : Z) (j : ℕ) := a⁻¹ • V z.1 j-γ • ((Real.sqrt d)⁻¹ • z.2 j)
  let K := 2000000000*p^3
  let A (i : ℕ) := {z : Z | ∃ r ≤ 2^(i-1), K*((2^(i-1) : ℕ) : ℝ)^(1/3 : ℝ) <
      ‖E z (dyadicSlabCut i+r)-E z (dyadicSlabCut i)‖}
  have hA (i : ℕ) (hi : i ≤ s) : M (A i) ≤ 6*ENNReal.ofReal (Real.exp (-p)) := by
    have hlen : 2^(i-1) ≤ 2^s := Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans hi)
    have hlog' : 2*Real.log (2*((2^(i-1) : ℕ) : ℝ)) ≤ p := by
      apply le_trans _ hlog
      gcongr
    apply (measure_mono ?_).trans (htail i (hi.trans hsL) p hp₂ hlog' hup)
    rintro z ⟨r,hr,hbad⟩
    refine ⟨r,hr,?_⟩
    let t := dyadicSlabCut i
    have he : E z (t+r)-E z t =
        a⁻¹ • (intervalEndpoint cfg' 0 (t+r) z.1-intervalEndpoint cfg' 0 t z.1) -
        γ • ((Real.sqrt d)⁻¹ • (z.2 (t+r : ℕ)-z.2 t)) := by
      simp only [E,V,intervalEndpoint,smul_sub]
      abel
    change K*_ < ‖E z (t+r)-E z t‖ at hbad
    rw [he] at hbad
    convert hbad using 1
    dsimp only [K]
    ring
  let bad := {z : Path d × BrownianTrajectory d | ∃ j ≤ n,
    3000000000000*a*(n : ℝ)^(1/3 : ℝ)*Real.log (2*n)^6 < ‖z.1 j-(β/Real.sqrt d) • z.2 j‖}
  have mb : MeasurableSet bad := by
    have he : bad = ⋃ j : ℕ, ⋃ (_ : j ≤ n), {z |
        3000000000000*a*(n : ℝ)^(1/3 : ℝ)*Real.log (2*n)^6 < ‖z.1 j-(β/Real.sqrt d) • z.2 j‖} := by
      ext z
      simp [bad]
    rw [he]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ?_
    exact (((measurable_pi_apply (X := fun _ : ℕ => Space d) j).comp measurable_fst).sub
      (((measurable_trajectory_eval (d := d) j).comp measurable_snd).const_smul (β/Real.sqrt d))).norm
  change M.map π bad ≤ _
  rw [Measure.map_apply mπ mb]
  apply (measure_mono_ae (t := ⋃ i ∈ Finset.range (s+1), A i) ?_).trans
  · apply (measure_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (fun i hi => hA i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans
    have hf := ENNReal.ofReal_le_ofReal hfail
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)] at hf
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat] using hf
  filter_upwards [hG.zero_ae] with z hz
  rintro ⟨j,hj,hbad⟩
  by_contra hnA
  have hgood (i : ℕ) (hi : i ≤ s) (r : ℕ) (hr : r ≤ 2^(i-1)) :
      ‖E z (dyadicSlabCut i+r)-E z (dyadicSlabCut i)‖ ≤ K*((2^(i-1) : ℕ) : ℝ)^(1/3 : ℝ) :=
    le_of_not_gt fun hh => hnA (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),r,hr,hh⟩)
  have hzero : E z 0 = 0 := by
    have hstart : V z.1 0 = 0 := rfl
    change z.2 0 = 0 at hz
    simp [E,hstart,hz]
  have hp' : 0 < p := by linarith only [hp₂]
  have hk : 0 ≤ K := by dsimp only [K]; positivity
  have hbase (r : ℕ) (hr : r ≤ 1) : ‖E z r-E z 0‖ ≤ K := by
    simpa [dyadicSlabCut] using hgood 0 (Nat.zero_le _) r (by simpa using hr)
  have hsucc (i : ℕ) (hi : i < s) (r : ℕ) (hr : r ≤ 2^i) :
      ‖E z (2^i+r)-E z (2^i)‖ ≤ K*((2^i : ℕ) : ℝ)^(1/3 : ℝ) := by
    simpa [dyadicSlabCut] using hgood (i+1) hi r (by simpa using hr)
  have hbound := accumulate_dyadic_errors (E z) hzero hk s hbase hsucc j (hj.trans hn')
  have ha : 0 < a := unitVolumeRadius_pos d
  have he : V z.1 j-(β/Real.sqrt d) • z.2 j = a • E z j := by
    have hcoef : a * (γ*(Real.sqrt d)⁻¹) = β/Real.sqrt d := by
      change a*((β/a)*(Real.sqrt d)⁻¹) = _
      field_simp
    simp only [E,smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul,hcoef]
  change 3000000000000*a*(n : ℝ)^(1/3 : ℝ)*Real.log (2*n)^6 < ‖V z.1 j-(β/Real.sqrt d) • z.2 j‖ at hbad
  rw [he,norm_smul,Real.norm_of_nonneg ha.le] at hbad
  have H := mul_le_mul_of_nonneg_left (hbound.trans hsize) ha.le
  linarith only [hbad,H]

end Capacity.Paper62
