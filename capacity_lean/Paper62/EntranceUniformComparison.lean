import Paper62.EntranceBaseComparison
import Paper62.EntranceInductionComparison
import Paper62.EntranceComparisonLaw
import Paper62.EntranceComparisonScales

/-! One comparison bound for the polynomial and post-base entrance segments of Lemma 6.2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace Capacity.Paper62

private theorem entrance_tail_resize {x y a c : ℝ} (_yp : 0≤y) (xp : 0≤x) (reach : x≤2*y)
    (cp : 0<c) (rate : 4*c≤a) : Real.exp (-a*y^2) ≤ Real.exp (-c*x^2) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp reach 2) cp.le,
    mul_le_mul_of_nonneg_right rate (sq_nonneg y)]

theorem entrance_uniform_comparison.{u} :
    ∃ c C h₀ : ℝ, 0<c ∧ 0<C ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ H S : ℕ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (S≤baseHorizon α d ∨ (baseHorizon α d<H ∧ 2*S<H ∧
        (∀ j ∈ Finset.Ioc (d^100) (H-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) ∧
        earlierCoreWindows μ cfg (baseHorizon α d) H A (Real.exp (h*d)) ε (ε/(10*(d+1))))) →
      ∀ n T : ℕ, 2≤n → 2≤T → let m := n+T
        d^40≤m → m≤S → m≤n^2 → m≤T^2 →
        entranceComparison μ cfg n T ((m:ℝ)^(0.49:ℝ)) (C*Real.exp (-c*(Real.log m)^2)) := by
  obtain ⟨c,C,H,cp,Cp,Hp,post⟩ := entrance_induction_comparison.{u}
  obtain ⟨J,Jp,base⟩ := entrance_base_comparison.{u}
  let b := min (1/100:ℝ) (c/4)
  have bp : 0<b := lt_min (by norm_num) (by positivity)
  refine ⟨b,1000+C,min H J,bp,by positivity,lt_min Hp Jp,?_⟩
  intro h₁ h1 hsmall α A B h αp sep hA hB hp gap
  have gain := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((2+C)^100)
  filter_upwards [base h₁ h1 (hsmall.trans (min_le_right ..)) α αp sep,
    post h₁ h1 (hsmall.trans (min_le_left ..)) α A B h 1 αp sep hA hB hp gap zero_lt_one,
    entrance_finite_comparison_scale,gain,eventually_ge_atTop 100] with d finite post scale gain dim
  intro H S Ω _ μ _ cfg poisson mc ε available n T n₂ t₂ m poly mS n2 t2
  have d100 : (100:ℝ)≤d := by exact_mod_cast dim
  have dp : 0<(d:ℝ) := by linarith only [d100]
  have dn := (Nat.le_self_pow (by decide : 40≠0) d).trans poly
  have small1 {k : ℕ} (pos : 2≤k) : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have m1 : (1:ℝ)≤m := small1 (by dsimp only [m]; omega)
  have mP := zero_lt_one.trans_le m1
  have n1 := small1 n₂
  have t1 := small1 t₂
  have Mlog := Real.log_nonneg m1
  have logRatio (k : ℕ) (k1 : (1:ℝ)≤k) (fits : m≤k^2) : Real.log m ≤ 2*Real.log k := by
    have R := Real.log_le_log mP (show (m:ℝ)≤(k:ℝ)^2 by exact_mod_cast fits)
    simpa only [Real.log_pow,Nat.cast_ofNat] using R
  have ln := logRatio n n1 n2
  have lt := logRatio T t1 t2
  have b1 : 4*b≤1/20 := by linarith only [(min_le_left (1/100:ℝ) (c/4) : b≤1/100)]
  have b2 : 4*b≤c := by linarith only [(min_le_right (1/100:ℝ) (c/4) : b≤c/4)]
  let E := Real.exp (-b*(Real.log m)^2)
  have Ep : 0<E := Real.exp_pos _
  let bad (σ : ℝ) := {w : (ℕ → Ω) × BrownianTrajectory d | ∃ j≤T, (m:ℝ)^(0.49:ℝ) <
    dist (intervalEndpoint cfg 0 (n+j) w.1-intervalEndpoint cfg 0 n w.1) (σ • w.2 j)}
  by_cases baseScale : m≤baseHorizon α d
  · obtain ⟨σ,band,coupled⟩ := finite poisson mc
    obtain ⟨M,prob,stream,br,ind,cost⟩ := coupled n
    refine ⟨σ,band,M,prob,stream,br,ind,?_⟩
    have tail := cost T t₂ baseScale
    have Tm : (T:ℝ)≤m := by exact_mod_cast (show T≤m by dsimp only [m]; omega)
    have rad := unitVolumeRadius_pos d
    have lM : Real.log (2*m) ≤ 2*Real.log (2*m) := by linarith [Real.log_nonneg (by linarith only [m1] : (1:ℝ)≤2*m)]
    have logT : 0≤Real.log (2*T) := Real.log_nonneg (by linarith only [t1])
    have logM : 0≤Real.log (2*m) := Real.log_nonneg (by linarith only [m1])
    have up := Real.log_le_log (by positivity : (0:ℝ)<2*T) (show 2*(T:ℝ)≤2*m by linarith only [Tm])
    have threshold : 26*unitVolumeRadius d*Real.log (2*(m:ℝ))^2 +
        3000000000000*unitVolumeRadius d*(T:ℝ)^(1/3:ℝ)*Real.log (2*T)^6 ≤ (m:ℝ)^(0.49:ℝ) := by
      apply le_trans _ ((scale (m:ℝ) (by exact_mod_cast poly)).trans
        (Real.rpow_le_rpow_of_exponent_le m1 (by norm_num)))
      gcongr
    have eM : Real.exp (-(Real.log (2*(m:ℝ)))^2) ≤ E := by
      have l := Real.log_le_log mP (by linarith only [m1] : (m:ℝ)≤2*m)
      simpa only [one_mul,neg_one_mul] using entrance_tail_resize logM Mlog (by linarith only [l,lM]) bp (show 4*b≤1 by linarith only [b1])
    have eT : Real.exp (-(Real.log (2*(T:ℝ)))^2) ≤ E := by
      have l := Real.log_le_log (zero_lt_one.trans_le t1) (by linarith only [t1] : (T:ℝ)≤2*T)
      simpa only [neg_one_mul] using entrance_tail_resize logT Mlog (by linarith only [lt,l]) bp (show 4*b≤1 by linarith only [b1])
    have charge : M (bad σ) ≤ 5*ENNReal.ofReal (Real.exp (-(Real.log (2*(m:ℝ)))^2)) + ENNReal.ofReal (6*Real.exp (-(Real.log (2*(T:ℝ)))^2)) := by
      apply (measure_mono ?_).trans tail
      rintro w ⟨j,hj,far⟩; exact ⟨j,hj,threshold.trans_lt far⟩
    apply le_trans (ENNReal.toReal_mono (by finiteness) charge) _
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal (by positivity : 0≤6*Real.exp (-(Real.log (2*(T:ℝ)))^2))]
    change _ ≤ (1000+C)*E
    linarith only [eM,eT,Ep,mul_nonneg Cp.le Ep.le]
  · obtain ⟨high,stop,prior,win⟩ := available.resolve_left (fun h => baseScale (mS.trans h))
    have big := (baseHorizon_spec α d).1.1.2
    have large : Real.exp (α*d) ≤ Real.log m := (Real.le_log_iff_exp_le mP).mpr (big.le.trans
      (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge baseScale))))
    have elig {k : ℕ} (k1 : (1:ℝ)≤k) (r : Real.log m ≤ 2*Real.log k) :
        (d:ℝ)^(-(1:ℝ))*Real.exp (α*d) ≤ Real.log k := by
      rw [Real.rpow_neg_one,inv_mul_eq_div,div_le_iff₀ dp]
      nlinarith only [large,r,mul_le_mul_of_nonneg_left (show (2:ℝ)≤d by linarith only [d100]) (Real.log_nonneg k1)]
    obtain ⟨σ,band,coupled⟩ := post H T high (by dsimp only [m] at mS; omega) poisson mc prior win
    obtain ⟨M,prob,stream,br,ind,cost⟩ := coupled n (by omega) (elig n1 ln)
    refine ⟨σ,band,M,prob,stream,br,ind,?_⟩
    have raw := cost T t₂ le_rfl (elig t1 lt)
    have gainM : 2+C ≤ (m:ℝ)^(0.01:ℝ) := by
      have g := Real.rpow_le_rpow (pow_nonneg (by positivity : 0≤2+C) 100)
        (gain.trans (by exact_mod_cast dn : (d:ℝ)≤m)) (by norm_num : (0:ℝ)≤0.01)
      rw [← Real.rpow_natCast (2+C) 100,← Real.rpow_mul (by positivity)] at g
      norm_num at g ⊢
      exact g
    have ep : 3*ε ≤ 0.48 := by
      dsimp only [ε]; rw [mul_one_div,div_le_iff₀ (by positivity)]; linarith only [hB,d100]
    have threshold (j : ℕ) (hj : j≤T) : 2*((n+j:ℕ):ℝ)^(3*ε)+C*((max T j:ℕ):ℝ)^(0.48:ℝ) ≤ (m:ℝ)^(0.49:ℝ) := by
      rw [max_eq_left hj]
      have nm : n+j≤m := by dsimp only [m]; omega
      have n1' : (1:ℝ)≤(n+j:ℕ) := by exact_mod_cast (show 1≤n+j by omega)
      have r := (Real.rpow_le_rpow_of_exponent_le n1' ep).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast nm : ((n+j:ℕ):ℝ)≤m) (by norm_num))
      have t := Real.rpow_le_rpow (Nat.cast_nonneg T) (by exact_mod_cast (show T≤m by dsimp only [m]; omega) : (T:ℝ)≤m) (by norm_num : (0:ℝ)≤0.48)
      calc
        _ ≤ (2+C)*(m:ℝ)^(0.48:ℝ) := by nlinarith only [r,mul_le_mul_of_nonneg_left t Cp.le]
        _ ≤ (m:ℝ)^(0.01:ℝ)*(m:ℝ)^(0.48:ℝ) := mul_le_mul_of_nonneg_right gainM (by positivity)
        _ = _ := by rw [← Real.rpow_add mP]; norm_num
    have e1 := entrance_tail_resize (Real.log_nonneg n1) Mlog ln bp b1
    have e2 := entrance_tail_resize (Real.log_nonneg t1) Mlog lt bp b2
    have e1' : Real.exp (-(Real.log n)^2/20)≤E := by convert e1 using 2; ring
    have charge : M (bad σ) ≤ 1000*ENNReal.ofReal (Real.exp (-(Real.log n)^2/20)) + ENNReal.ofReal (C*Real.exp (-c*(Real.log T)^2)) := by
      apply (measure_mono ?_).trans raw
      rintro w ⟨j,hj,far⟩; exact ⟨j,hj,(threshold j hj).trans_lt far⟩
    apply le_trans (ENNReal.toReal_mono (by finiteness) charge) _
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal (by positivity : 0≤C*Real.exp (-c*(Real.log T)^2))]
    change _ ≤ (1000+C)*E
    nlinarith only [e1',mul_le_mul_of_nonneg_left e2 Cp.le]

end Capacity.Paper62

