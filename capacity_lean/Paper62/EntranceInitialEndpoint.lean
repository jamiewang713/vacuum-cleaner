import Paper62.EntranceComparisonScales
import Paper62.EntranceDoublingTube
import Paper62.EntranceReferenceError
import Paper62.Coupling

/-! The terminal vector constraints on the independent increments in the initialization on page 21. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Capacity.Paper62

private theorem reference_endpoint_transfer {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0<d) {ρ : ℝ} (rp : 0<ρ)
    {U : Set (Space d)} (mU : MeasurableSet U) :
    poissonGreedyLaw μ cfg 0 {Z | Z n ∈ U} ≤
      iidReferencePathLaw (poissonFirstJumpLaw μ cfg) 0 n {Z | Z n ∈ U} + finiteComparisonError d n ρ := by
  obtain ⟨γ,_,walk,ref,error⟩ := hp.exists_finite_reference_coupling hd 0 n rp
  let A := {Z : Path d | Z n ∈ U}
  have mA : MeasurableSet A := mU.preimage (measurable_pi_apply n)
  have incl : (Prod.fst ⁻¹' A) ⊆ (Prod.snd ⁻¹' A) ∪ comparisonBad n ρ := by
    intro w hw
    by_cases h : w.1 n=w.2 n
    · apply Or.inl
      change w.2 n ∈ U
      rw [← h]; exact hw
    · exact Or.inr (Or.inl ⟨n,le_rfl,h⟩)
  have cost := (measure_mono (μ:=γ) incl).trans ((measure_union_le _ _).trans (add_le_add le_rfl error))
  rw [← Measure.map_apply measurable_fst mA,walk,Measure.map_apply (measurable_freezePath n) mA,
    ← Measure.map_apply measurable_snd mA,ref] at cost
  have frozen : freezePath n ⁻¹' A=A := by ext Z; simp [A,freezePath]
  rwa [frozen] at cost

theorem entrance_initial_endpoint.{u} : ∃ K p : ℝ, 1 ≤ K ∧ 0<p ∧ ∀ᶠ d : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg →
    ∀ e : Space d, ‖e‖=1 → let a := d^20
      ENNReal.ofReal p ≤ iidReferencePathLaw (poissonFirstJumpLaw μ cfg) 0 (a^2)
        {Z | inner ℝ e (Z (a^2)) ∈ Icc (1.02*(a:ℝ)) (1.07*a) ∧ ‖Z (a^2)‖ ≤ K*Real.sqrt d*a} := by
  obtain ⟨K,q,hK,hq,_,trial⟩ := entrance_doubling_tube.{0}
  obtain ⟨c,H,cp,Hp,base⟩ := proposition_two_one.{u}
  let α := H/40
  have αp : 0<α := by dsimp only [α]; positivity
  have sep : 20*α<H := by dsimp only [α]; linarith
  have err := (summable_logSquareTail (by norm_num : (0:ℝ)<1)).tendsto_atTop_zero
  obtain ⟨D,hD⟩ := eventually_atTop.mp (err.eventually (gt_mem_nhds (by positivity : (0:ℝ)<q/24)))
  refine ⟨K,q/2,hK,by positivity,?_⟩
  filter_upwards [base H Hp le_rfl α αp sep,route_diffusion_interval cp,entrance_finite_comparison_scale,
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr αp) (show (0:ℝ)<1 by norm_num) 40,
    entrance_reference_error (p:=q/4) (by positivity),eventually_ge_atTop (max 100 D)] with d main band scale growth ref large
  intro Ω _ μ cfg hp e unit a
  have hd : 0<d := by omega
  have d100 : (100:ℝ) ≤ d := by exact_mod_cast (show 100≤d by omega)
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  let n := a^2
  have nc : (n:ℝ)=(d:ℝ)^40 := by dsimp only [n,a]; push_cast; ring
  have dn : d≤n := by dsimp only [n,a]; exact (Nat.le_self_pow (by decide) d).trans (Nat.le_self_pow (by decide) _)
  have two : 2 ≤ n := by omega
  have ap : 0<(a:ℝ) := by dsimp only [a]; positivity
  have rn : (n:ℝ)=(a:ℝ)^2 := by dsimp only [n]; push_cast; rfl
  have sc := scale (n:ℝ) nc.ge
  have fit : (n:ℝ)^(2/5:ℝ) ≤ (a:ℝ)/100 := by
    rw [nc,← Real.rpow_natCast (d:ℝ) 40,← Real.rpow_mul dp.le]
    norm_num
    change (d:ℝ)^16 ≤ ((d^20:ℕ):ℝ)/100
    push_cast
    have d1 : (1:ℝ) ≤ d := by linarith
    have d4 : (100:ℝ) ≤ (d:ℝ)^4 := d100.trans (le_self_pow₀ d1 (by decide : 4≠0))
    nlinarith only [mul_le_mul_of_nonneg_left d4 (pow_nonneg dp.le 16)]
  let N := baseHorizon α d
  let L := Nat.log 2 ⌊Real.exp (Real.exp (α*d))⌋₊+1
  have dyad : 2^L=N := rfl
  have within : n ≤ N := by
    rw [one_mul,← Real.exp_nat_mul,mul_comm (d:ℝ) α] at growth
    have h := (baseHorizon_spec α d).1.1.2
    have ex : Real.exp (α*d) ≤ Real.exp (Real.exp (α*d)) := by linarith only [Real.add_one_le_exp (Real.exp (α*d))]
    exact_mod_cast (show (n:ℝ) ≤ (N:ℝ) from (nc.le.trans growth).trans (ex.trans h.le))
  obtain ⟨_,_,_,coef,comp⟩ := main hp
  obtain ⟨M,prob,walk,br,tail⟩ := comp L dyad.le
  let W := poissonGreedyLaw μ cfg 0
  let σ := Real.sqrt ((∫ Z, ‖Z N‖^2 ∂W)/(N:ℝ))/Real.sqrt d
  have interval : σ ∈ Icc 0.1 0.4 := band _ (coef N (show 1 ≤ N by omega) le_rfl)
  let U := {x : Space d | inner ℝ e x ∈ Icc (1.02*(a:ℝ)) (1.07*(a:ℝ)) ∧ ‖x‖ ≤ K*Real.sqrt d*a}
  have mU : MeasurableSet U := (measurableSet_Icc.preimage (show Measurable (fun x : Space d => inner ℝ e x) by fun_prop)).inter
    (measurableSet_le measurable_norm measurable_const)
  let F := {w : Path d × BrownianTrajectory d | ∃ j ≤ n, 3000000000000*unitVolumeRadius d*(n:ℝ)^(1/3:ℝ)*Real.log (2*n)^6 <
    ‖w.1 j-σ • w.2 j‖}
  have raw : M F ≤ ENNReal.ofReal (6*Real.exp (-(Real.log (2*n))^2)) := tail n two (dyad ▸ within)
  have Fcost : M.real F ≤ q/4 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top raw
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    have t := hD n (by omega)
    change Real.exp (-1*(Real.log (2*(n:ℝ)))^2)<q/24 at t
    rw [neg_one_mul] at t
    change (M F).toReal ≤ q/4
    linarith only [h,t]
  have good := trial hd br (fun w => w.2.continuous) interval e unit ap (n:ℝ≥0)
    (show ((n:ℝ≥0):ℝ) ∈ Icc ((a:ℝ)^2) (3*(a:ℝ)^2) by change (n:ℝ) ∈ _; rw [rn]; exact ⟨le_rfl,by nlinarith only [sq_nonneg (a:ℝ)]⟩)
  let A := {w : Path d × BrownianTrajectory d | w.1 n ∈ U}
  have total : q ≤ M.real A + M.real F := by
    apply good.trans ((measureReal_mono (μ:=M) _ (measure_ne_top M _)).trans (measureReal_union_le A F))
    rintro w ⟨all,endpt⟩
    by_cases bad : w ∈ F
    · exact Or.inr bad
    have diff : ‖w.1 n-σ • w.2 n‖ ≤ (a:ℝ)/100 := by
      apply le_trans (le_of_not_gt fun h => bad ⟨n,le_rfl,h⟩) (le_trans _ fit)
      have rp := unitVolumeRadius_pos d
      linarith only [sc,show 0 ≤ 26*unitVolumeRadius d*Real.log (2*(n:ℝ))^2 by positivity]
    have h := abs_real_inner_le_norm e (w.1 n-σ • w.2 n)
    rw [unit,one_mul,inner_sub_right] at h
    obtain ⟨lo,hi⟩ := abs_le.mp (h.trans diff)
    have norm := norm_add_le (w.1 n-σ • w.2 n) (σ • w.2 n)
    rw [sub_add_cancel] at norm
    have k1 := one_le_mul_of_one_le_of_one_le hK (Real.one_le_sqrt.mpr (show (1:ℝ)≤d by linarith only [d100]))
    exact Or.inl ⟨⟨by linarith only [lo,endpt.1,ap],by linarith only [hi,endpt.2,ap]⟩,
      by linarith only [norm,diff,(all n le_rfl).2,mul_le_mul_of_nonneg_right k1 ap.le,ap]⟩
  obtain ⟨ρ,rp,_,error⟩ := ref
  let R := iidReferencePathLaw (poissonFirstJumpLaw μ cfg) 0 n
  have := hp.firstJumpLaw_probability
  have := iidReferencePathLaw_probability (poissonFirstJumpLaw μ cfg) (0:Space d) n
  let A' := {Z : Path d | Z n ∈ U}
  have original : M.real A = W.real A' := congrArg ENNReal.toReal (walk.measure_eq (mU.preimage (measurable_pi_apply n)))
  rw [original] at total
  have diff := (reference_endpoint_transfer (n:=n) hp hd rp mU).trans (add_le_add le_rfl (error n (by dsimp only [n,a]; omega)))
  have money : W.real A' ≤ R.real A' + q/4 := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top R A',ENNReal.ofReal_ne_top⟩) diff
    rw [ENNReal.toReal_add (measure_ne_top R A') ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at h
    have one := one_le_pow₀ (by linarith only [d100] : (1:ℝ)≤d) (n:=40)
    exact h.trans (add_le_add_right (div_le_self (by positivity) one) _)
  apply (ENNReal.ofReal_le_ofReal (show q/2 ≤ R.real A' by linarith only [total,Fcost,money])).trans_eq
  exact ENNReal.ofReal_toReal (measure_ne_top R A')

end Capacity.Paper62

