import Paper62.EntranceInitialization
import Paper62.EntranceTerminalBudget
import Paper62.EntranceTerminalStep
import Paper62.EntranceDepthClocks
import Paper62.EntranceDyadicWalk

/-! Lemma 6.2 in coordinates centred at the nearest history point, given the two segment
comparisons on page 21. The initialization and all Brownian probabilities are model theorems. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal
namespace Capacity.Paper62

theorem entrance_of_segment_comparisons.{u} :
    ∃ K q B : ℝ, 1≤K ∧ 0<q ∧ q≤1 ∧ 0<B ∧ ∀ {α c C : ℝ}, 0<α → 0<c → 0<C → ∀ K₀ : ℝ,
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
    ∀ (s : ℝ), 0<s → (d:ℝ)^(-K₀)*Real.exp (α*d) ≤ Real.log s →
    let a : ℕ → ℕ := fun i => 2^i*d^20
    let n : ℕ → ℕ := fun i => 1+(a i)^2
    (∀ i : ℕ, 100*K^2*d*(a (i+1):ℝ) ≤ s → entranceComparison μ cfg (n i) (3*(a i)^2)
      ((a i:ℝ)/100) (C*Real.exp (-c*(Real.log (a i))^2))) →
    (∀ i : ℕ, 100*K^2*d*(a i:ℝ) ≤ s → s < 200*K^2*d*(a i:ℝ) →
      entranceComparison μ cfg (n i) (⌈s^2⌉₊-n i) ((a i:ℝ)/16) (C*Real.exp (-c*(Real.log s)^2))) →
    ∀ (e z : Space d) (D : Set (Space d)), ‖e‖=1 → ‖z‖≤1/4 →
    ball (s • e) (3*s+4) ⊆ D ∩ (cthickening 5 Dᶜ)ᶜ →
    ENNReal.ofReal (Real.exp (-B*(d:ℝ)^4)*s^(-(Real.log (2/q)/Real.log 2))) ≤
      poissonGreedyLaw μ cfg z (bufferedSeedEntrance D (s • e) s ⌈s^2⌉₊) := by
  obtain ⟨J,p,j1,pp,init⟩ := entrance_initialization.{u}
  obtain ⟨L,q,l1,qp,q1,steps⟩ := entrance_dyadic_walk.{u}
  let K := max J L
  have k1 : 1≤K := j1.trans (le_max_left ..)
  have kp := zero_lt_one.trans_le k1
  let κ := 1/(6400*K^2)
  have κp : 0<κ := by dsimp only [κ]; positivity
  obtain ⟨B,bp,terminal⟩ := entrance_terminal_step (width:=κp)
  let A := Real.log (2/q)/Real.log 2
  refine ⟨K,q,B+1,k1,qp,q1,by positivity,?_⟩
  intro α c C αp cp Cp K₀
  filter_upwards [init,steps (K:=K) (le_max_right ..) cp Cp pp,
    entrance_terminal_budget αp cp Cp (show 0<p/2 by positivity) K₀ A B,
    entrance_log_scale αp K₀ 82,
    eventually_scaled_polynomial_le (Real.one_lt_exp_iff.mpr zero_lt_one) (show 0<2/p by positivity) 40,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 100 (100*K^2))]
    with d init steps budget grow absorb dim
  intro Ω _ μ _ cfg hp hc s sp cutoff a n compare finish e z D unit near ambient
  have d100 : (100:ℝ) ≤ d := (le_max_left ..).trans dim
  have d1 : (1:ℝ)≤d := by linarith only [d100]
  have hd : 0<d := by exact_mod_cast (zero_lt_one.trans_le d1)
  have dp := zero_lt_one.trans_le d1
  have size (m : ℕ) (h : m≤82) : (d:ℝ)^m ≤ s := by
    apply (pow_le_pow_right₀ d1 h).trans ((grow.trans cutoff).trans _)
    linarith only [Real.log_le_sub_one_of_pos sp]
  have seedRoom : (d:ℝ)*((d^20:ℕ):ℝ)^4 ≤ s := by push_cast; linarith only [size 81 (by decide)]
  have startRoom : 100*K^2*d*(d^20:ℕ) ≤ s := by
    have h := (le_max_right ..).trans dim
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg dp.le 21),size 22 (by decide)]
  obtain ⟨i,lr,ur,iterations⟩ := entrance_final_depth hd (pow_pos hd 20) k1 startRoom
  change 100*(K*Real.sqrt d)^2*(a i:ℝ) ≤ s at lr
  change s < 200*K^2*d*(a i:ℝ) at ur
  have rad : 100*K^2*d*(a i:ℝ) ≤ s := by
    have h := lr
    rw [mul_pow,Real.sq_sqrt dp.le] at h
    linarith only [h]
  let W := poissonGreedyLaw μ cfg z
  have := hp.greedyLaw_isProbabilityMeasure z
  have first := init hp e z unit near s seedRoom
  have initMass : p/(d:ℝ)^40 ≤ W.real (entranceDepthAt e s K (a 0) (n 0)) := by
    have incl : entranceDepthAt e s J ((d^20:ℕ):ℝ) (1+(d^20)^2) ⊆ entranceDepthAt e s K (a 0) (n 0) := by
      simp only [a,n,pow_zero,one_mul]
      intro v hv
      exact ⟨hv.1,hv.2.1,hv.2.2.trans (by gcongr; exact le_max_left ..)⟩
    have h := ENNReal.toReal_mono (measure_ne_top W _) (first.trans (measure_mono incl))
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    have pow : ((d^20:ℕ):ℝ)^2=(d:ℝ)^40 := by push_cast; ring
    rw [pow] at h
    exact h
  have depth := steps hp hc e z s i unit lr initMass (by
    intro j hj
    apply compare j
    have order : a (j+1) ≤ a i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr order) (by positivity)).trans rad)
  let T := ⌈s^2⌉₊-n i
  have ha : 0<a i := by dsimp only [a]; positivity
  have alarge : 100≤(a i:ℝ) := by
    have h := (Nat.le_self_pow (n:=20) (by decide) d).trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<2) i))
    exact d100.trans (by exact_mod_cast h : (d:ℝ)≤a i)
  obtain ⟨ht,sum,root,narrow⟩ := entrance_terminal_clock hd ha k1 lr ur
  obtain ⟨σ,band,M,prob,stream,br,ind,tail⟩ := finish i rad ur
  let Z := fun w j => z+intervalEndpoint cfg 0 j w
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have cost : M.real {w | ∃ j≤T, (a i:ℝ)/16 < dist (Z w.1 (n i+j)-Z w.1 (n i)) (σ • w.2 j)} ≤ C*Real.exp (-c*(Real.log s)^2) := by
    simpa only [Z,add_sub_add_left_eq_sub] using tail
  have start : dist z (s • e)<s+1 := by
    have h := dist_triangle z 0 (s • e)
    rw [dist_zero_right,dist_zero_left,norm_smul,Real.norm_of_nonneg sp.le,unit,mul_one] at h
    linarith only [h,near]
  have h := terminal hd (show 0<n i by dsimp [n]; omega) ht hc e z D s K (a i) unit alarge
    (one_le_mul_of_one_le_of_one_le k1 (Real.one_le_sqrt.mpr d1)) lr root narrow start ambient band stream br ind _ cost
  have law := entrance_walk_law hp hc hd z
  have eq (U : Set (Path d)) (mU : MeasurableSet U) : P.real (Z ⁻¹' U)=W.real U := congrArg ENNReal.toReal (law.measure_eq mU)
  change Real.exp (-B*(d:ℝ)^4)*P.real (Z ⁻¹' entranceDepthAt e s K (a i) (n i)) - _ ≤
    P.real (Z ⁻¹' bufferedSeedEntrance D (s • e) s (n i+T)) at h
  rw [eq _ (measurableSet_entranceDepthAt ..),eq _ (measurableSet_bufferedSeedEntrance ..),show n i+T=⌈s^2⌉₊ from sum] at h
  have loss := budget s sp cutoff
  have dyad := entrance_doubling_exponent qp q1 iterations
  have prev := (mul_le_mul_of_nonneg_left dyad (by positivity : 0≤p/(d:ℝ)^40)).trans depth
  let b := Real.exp (-B*(d:ℝ)^4)
  have base := mul_le_mul_of_nonneg_left prev (by positivity : 0≤b)
  have pay : (p/2)/(d:ℝ)^40*b*s^(-A) ≤ W.real (bufferedSeedEntrance D (s • e) s ⌈s^2⌉₊) := by
    change C*Real.exp (-c*(Real.log s)^2) ≤ (p/2)/(d:ℝ)^40*b*s^(-A) at loss
    change b*((p/(d:ℝ)^40)*s^(-A)) ≤ b*W.real (entranceDepthAt e s K (a i) (n i)) at base
    change b*_ - _ ≤ _ at h
    let v := (p/2)/(d:ℝ)^40*b*s^(-A)
    have twice : b*((p/(d:ℝ)^40)*s^(-A))=v+v := by dsimp only [v]; ring
    rw [twice] at base
    change _ ≤ v at loss
    change v ≤ _
    linarith only [base,h,loss]
  have coeff : Real.exp (-(d:ℝ)^4) ≤ (p/2)/(d:ℝ)^40 := by
    rw [Real.exp_neg,le_div_iff₀ (pow_pos dp 40),inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
    rw [← Real.exp_nat_mul,mul_one,div_mul_eq_mul_div,div_le_iff₀ pp] at absorb
    have bigger := Real.exp_le_exp.mpr (le_self_pow₀ d1 (by decide : 4≠0))
    nlinarith only [absorb,mul_le_mul_of_nonneg_right bigger pp.le]
  have claim := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (Real.exp_pos _).le)
    (Real.rpow_nonneg sp.le (-A))).trans pay
  change ENNReal.ofReal _ ≤ W _
  apply (ENNReal.ofReal_le_ofReal _).trans_eq (ENNReal.ofReal_toReal (measure_ne_top W _))
  change Real.exp (-(B+1)*(d:ℝ)^4)*s^(-A) ≤ _
  rw [show -(B+1)*(d:ℝ)^4 = -(d:ℝ)^4+(-B*(d:ℝ)^4) by ring,Real.exp_add]
  exact claim

end Capacity.Paper62

