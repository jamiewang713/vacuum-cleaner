import Paper62.LemmaSixTwo
import Paper62.HeavyBallCutoffScale
import Paper62.RetainedCubes

/-! The seed entrance test at every retained cell of Proposition 6.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal
namespace Capacity.Paper62

/-- Uniform seed mass, with the same nearest point, fine-grid representative
and rounded entrance duration as in Proposition 6.1. -/
theorem heavy_ball_seed_test.{u} :
    ∃ q C h₀ : ℝ, 0<q ∧ q≤1 ∧ 0<C ∧ 0<h₀ ∧ ∀ h₁ : ℝ, 0<h₁ → h₁≤h₀ →
      ∀ α A B h : ℝ, 0<α → 20*α<h₁ → 0≤A → 0≤B → 0<h → 6*h<Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d<n →
      let R := ⌊Real.sqrt n/10⌋₊
      let γ := 1/(10*((d:ℝ)+B+1))
      let ε := 1/(1000*((d:ℝ)+B+1))
      let δ := ε/(10*((d:ℝ)+1))
      ∀ s : ℝ, (⌈(R:ℝ)^δ⌉₊:ℝ)≤s → 1000*s≤R →
      let ℓ := s^γ
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖≤(j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε δ →
      ∀ (o x : Space d) (F : Set (Space d)), IsClosed F → dist x o≤2.7*R →
      ∃ (foot : GridIndex d → Space d) (anchor : GridIndex d → GridIndex d),
        ∀ k ∈ retainedCubeIndices x s ℓ F,
          let y := bufferedCubeCenter ℓ k
          let a := dist y (foot k)
          let z := capacityGridPoint (anchor k)
          foot k ∈ F ∧ a=infDist y F ∧ dist z (foot k)≤1/4 ∧
          ENNReal.ofReal (Real.exp (-C*(d:ℝ)^4)*ℓ^(-(Real.log (2/q)/Real.log 2))) ≤
            poissonGreedyLaw μ cfg z (bufferedSeedEntrance (ball o (4*(R:ℝ))) y a ⌈a^2⌉₊) := by
  obtain ⟨q,C,h₀,qp,q1,Cp,hp,test⟩ := lemma_six_two.{u}
  let a₀ := Real.log (2/q)/Real.log 2
  have ap : 0<a₀ := div_pos (Real.log_pos ((one_lt_div qp).mpr (by linarith only [q1]))) (Real.log_pos (by norm_num))
  refine ⟨q,C+a₀,h₀,qp,q1,by positivity,hp,?_⟩
  intro h₁ h1 small α A B h pos gap hA hB hpos sep
  filter_upwards [test h₁ h1 small α A B h 6 pos gap hA hB hpos sep,
    heavy_ball_buffer_log_scale pos hB,entrance_log_scale pos 6 2,induction_log_scales pos,eventually_ge_atTop 10]
    with d entrance cutoff grow scales hd
  intro n beyond R γ ε δ s band ratio ℓ Ω _ μ _ cfg poisson hc prior windows o x F closed center
  have dr : (10:ℝ)≤d := by exact_mod_cast hd
  have dp : (0:ℝ)<d := by linarith only [dr]
  have d1 : (1:ℝ)≤d := by linarith only [dr]
  have gp : 0<γ := by dsimp only [γ]; positivity
  have g1 : γ≤1 := by dsimp only [γ]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [dr,hB]
  have ge : γ/100=ε := by dsimp only [γ,ε]; field_simp; ring
  have de : γ/(100*(10*((d:ℝ)+1)))=δ := by dsimp only [δ]; rw [← ge]; field_simp
  have r1 : (1:ℝ)≤R := by
    have hR := (scales n beyond).1
    change Real.exp (α*d)/3≤Real.log R at hR
    have rp : 0<R := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Real.log_zero] at hR; linarith [Real.exp_pos (α*d)]
    exact_mod_cast rp
  have s1 : 1≤s := (Real.one_le_rpow r1 (by dsimp only [δ]; positivity)).trans ((Nat.le_ceil _).trans band)
  have sp := zero_lt_one.trans_le s1
  have lp : 0<ℓ := Real.rpow_pos_of_pos sp _
  have ls : ℓ≤s := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le s1 g1
  have scale := cutoff n beyond s (by rwa [de])
  let L := (d:ℝ)^(-(6:ℝ))*Real.exp (α*d)
  have shift : (d:ℝ)^(-(5:ℝ))*Real.exp (α*d)=L*d := by
    dsimp only [L]
    rw [show -(5:ℝ) = -6+1 by norm_num,Real.rpow_add dp,Real.rpow_one]
    ring
  rw [shift] at scale
  obtain ⟨foot,anchor,reps⟩ := retained_cube_representatives (by omega) x s lp closed
  refine ⟨foot,anchor,?_⟩
  intro k hk y a z
  obtain ⟨member,eq,near,_⟩ := reps k hk
  refine ⟨member,eq,near,?_⟩
  obtain ⟨yc,lo,hi⟩ := (mem_retainedCubeIndices (by omega) x s lp F k).mp hk
  change dist y x<1.7*s at yc
  change 0.9*ℓ ≤ infDist y F at lo
  change infDist y F≤1.1*ℓ at hi
  change a=infDist y F at eq
  rw [← eq] at lo hi
  have aPos : 0<a := by linarith only [lo,lp]
  have loglo := Real.log_le_log lp (show ℓ≤2*a by linarith only [lo,lp])
  rw [Real.log_mul (by norm_num) aPos.ne'] at loglo
  have long : L≤Real.log a := by
    have L1 : 1≤L := (one_le_pow₀ d1 (n:=2)).trans grow
    nlinarith only [mul_le_mul_of_nonneg_right dr (zero_le_one.trans L1),scale,loglo,L1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ncap : 2*⌈a^2⌉₊<n := by
    have cut : (R:ℝ)≤Real.sqrt n/10 := Nat.floor_le (by positivity)
    have square := pow_le_pow_left₀ (Nat.cast_nonneg R) cut 2
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at square
    have sub : a≤(R:ℝ) := by linarith only [hi,ls,ratio,sp]
    exact_mod_cast (show (2:ℝ)*⌈a^2⌉₊<n by nlinarith only [square,Nat.ceil_lt_add_one (sq_nonneg a),pow_le_pow_left₀ aPos.le sub 2,one_le_pow₀ r1 (n:=2)])
  let e := a⁻¹ • (y-foot k)
  have an : ‖y-foot k‖=a := (dist_eq_norm ..).symm
  have unit : ‖e‖=1 := by dsimp only [e]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr aPos.le),an,inv_mul_cancel₀ aPos.ne']
  have target : foot k+a • e=y := by dsimp only [e]; rw [smul_smul,mul_inv_cancel₀ aPos.ne',one_smul]; abel
  have room : ball y (3*a+4) ⊆ ball o (4*(R:ℝ)) ∩ (cthickening 5 (ball o (4*(R:ℝ)))ᶜ)ᶜ := by
    intro u hu
    change dist u y<3*a+4 at hu
    have spare : dist u o+6<4*(R:ℝ) := by
      linarith only [dist_triangle u y o,dist_triangle y x o,center,yc,hu,hi,ls,ratio,s1]
    refine ⟨(by change dist u o<_; linarith only [spare]),?_⟩
    intro hit
    obtain ⟨v,outside,nearby⟩ := mem_thickening_iff.mp (cthickening_subset_thickening'
      (by norm_num : (0:ℝ)<6) (by norm_num : (5:ℝ)<6) _ hit)
    apply outside
    change dist v o<_
    linarith only [dist_triangle v u o,dist_comm v u,nearby,spare]
  have mass := entrance n a aPos long poisson hc (Or.inr ⟨beyond,ncap,prior,windows⟩) (foot k) z e
    (ball o (4*(R:ℝ))) unit near (by rwa [target])
  rw [target] at mass
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) mass
  change Real.exp (-(C+a₀)*(d:ℝ)^4)*ℓ^(-a₀)≤Real.exp (-C*(d:ℝ)^4)*a^(-a₀)
  rw [Real.rpow_def_of_pos lp,Real.rpow_def_of_pos aPos,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have upper := Real.log_le_log aPos (show a≤2*ℓ by linarith only [hi,lp])
  rw [Real.log_mul (by norm_num) lp.ne'] at upper
  nlinarith only [mul_le_mul_of_nonneg_right upper ap.le,
    mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) ap.le,
    mul_le_mul_of_nonneg_right (one_le_pow₀ d1 (n:=4)) ap.le]

end Capacity.Paper62
