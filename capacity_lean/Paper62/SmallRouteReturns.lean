import Paper62.RouteFluctuations
import Capacity.BrownianExpandingBall

/-! Uniform avoidance of the test ball at integer times on the small-radius
route. The bounded-radius part uses the allowed exponential band of radii. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal Topology
namespace Capacity.Paper62

private theorem small_coordinates {d : ℕ} (hd : 0 < d) (y : Space d) {r : ℝ} (hr : 0 < r)
    (hy : ‖y‖ ≤ r) : ∃ J : Finset (Fin d), J.card = d/2 ∧
      ∀ i ∈ J, |y i| ≤ 2*r/Real.sqrt d := by
  let I := Finset.univ.filter fun i : Fin d => |y i| ≤ 2*r/Real.sqrt d
  let K := Finset.univ \ I
  have root : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have total : K.card+I.card = d := by
    have hI : I.card ≤ d := by simpa using Finset.card_le_univ I
    simp [K,Finset.card_sdiff_of_subset,hI]
  have card : d/2 ≤ I.card := by
    by_contra! few
    have sz : d ≤ 2*K.card := by omega
    have weight : (K.card:ℝ)*(2*r/Real.sqrt d)^2 ≤ ‖y‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _ = ∑ _i ∈ K, (2*r/Real.sqrt d)^2 := by simp
        _ ≤ ∑ i ∈ K, y i^2 := by
          apply Finset.sum_le_sum
          intro i hi
          have h := (Finset.mem_sdiff.mp hi).2
          have out : 2*r/Real.sqrt d ≤ |y i| := by simpa [I] using (not_le.mp (show ¬ |y i| ≤ 2*r/Real.sqrt d from fun hh => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))).le
          simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) out 2
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg d),← mul_div_assoc] at weight
    have h := (div_le_iff₀ (Nat.cast_pos.mpr hd)).mp weight
    have sz' : (d:ℝ) ≤ 2*K.card := by exact_mod_cast sz
    nlinarith only [h,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_right sz' (sq_nonneg r),mul_pos (Nat.cast_pos.mpr hd : (0:ℝ)<d) (sq_pos_of_pos hr)]
  obtain ⟨J,hJ,num⟩ := Finset.exists_subset_card_eq card
  exact ⟨J,num,fun i hi => (Finset.mem_filter.mp (hJ hi)).2⟩

/-- At time at least s², a translated ball of radius 3s has to constrain at
least half of the independent Gaussian coordinates. The estimate is uniform
in both spatial points and in the physical diffusion interval. -/
theorem small_route_ball_at {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space d} (hB : StandardBrownianMotion B P) (v x : Space d)
    {s σ : ℝ} (hs : 0 < s) (hσ : σ ∈ Icc 0.1 0.4) {j : ℕ} (hj : s^2 ≤ j) :
    P.real {w | ‖v+σ • B j w-x‖ ≤ 3*s} ≤ 2^d*(120/Real.sqrt d)^(d/2) := by
  let := hB.gaussian.isProbabilityMeasure
  let I := (Finset.univ : Finset (Fin d)).powersetCard (d/2)
  let z i := (x i-v i)/σ
  let r := 6*s/(Real.sqrt d*σ)
  let E (J : Finset (Fin d)) := {w | ∀ i ∈ J, |B j w i-z i| ≤ r}
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have root := Real.sqrt_pos.mpr dp
  have sp : 0 < σ := by linarith [hσ.1]
  have jp : (0:ℝ) < j := (sq_pos_of_pos hs).trans_le hj
  have sub : {w | ‖v+σ • B j w-x‖ ≤ 3*s} ⊆ ⋃ J ∈ I, E J := by
    intro w hw
    obtain ⟨J,num,hJ⟩ := small_coordinates hd (v+σ • B j w-x) (by positivity : 0<3*s) hw
    refine mem_iUnion₂.mpr ⟨J,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,num⟩,?_⟩
    intro i hi
    have h := hJ i hi
    change |v i+σ*B j w i-x i| ≤ _ at h
    have eq : v i+σ*B j w i-x i = σ*(B j w i-z i) := by dsimp [z]; field_simp; ring
    rw [eq,abs_mul,abs_of_pos sp] at h
    change _ ≤ 6*s/(Real.sqrt d*σ)
    rw [← div_div,le_div_iff₀ sp]
    rw [mul_comm,show 6*s=2*(3*s) by ring]
    exact h
  have each (J) (hJ : J ∈ I) : P.real (E J) ≤ (120/Real.sqrt d)^(d/2) := by
    have num := (Finset.mem_powersetCard.mp hJ).2
    let f := J.orderEmbOfFin num
    have fam := brownian_family_of_euclidean hB.gaussian hB.mean hB.covariance hB.continuous_paths
    have box := brownian_cube_endpoint_upper (fam.reindex f f.injective) (t := (j:ℕ)) (by exact_mod_cast jp)
      (fun i => z (f i)) (show 0 ≤ r by dsimp [r]; positivity)
    have inc : E J ⊆ {w | (fun i => B j w (f i)) ∈ coordinateCube (fun i => z (f i)) r} :=
      fun _ hw i => hw _ (J.orderEmbOfFin_mem num i)
    apply ((measureReal_mono (μ := P) inc).trans box).trans
    apply pow_le_pow_left₀ (by dsimp [r]; positivity)
    have js : s ≤ Real.sqrt (j:ℝ) := (Real.le_sqrt hs.le jp.le).mpr hj
    change 2*(6*s/(Real.sqrt d*σ))/Real.sqrt (j:ℝ) ≤ 120/Real.sqrt d
    field_simp
    nlinarith only [mul_le_mul hσ.1 js hs.le sp.le]
  have count : I.card ≤ 2^d := by
    have inc : I ⊆ (Finset.univ : Finset (Fin d)).powerset := fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
    simpa using Finset.card_le_card inc
  apply ((measureReal_mono (μ := P) sub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le I E).trans (Finset.sum_le_sum each))).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

private theorem small_route_sum_decay (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℝ, 1 ≤ s → s ≤ 2*Real.exp (A*d) →
      (s^(5/2:ℝ)+1)*2^d*(120/Real.sqrt d)^(d/2) ≤ 16*Real.exp (-(d:ℝ)) := by
  have grow := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (120*Real.exp (12*(A+2)))
  filter_upwards [grow,eventually_ge_atTop 3] with d large hd
  intro s hs bound
  have dr : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  have base : 120/Real.sqrt d ≤ Real.exp (-(12*(A+2))) := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.sqrt_pos.mpr dr) (Real.exp_pos _)]
    simpa only [one_mul,Function.comp_apply] using large
  have spow : s^(5/2:ℝ) ≤ s^3 := by
    exact (Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (5/2:ℝ)≤3)).trans_eq (Real.rpow_natCast s 3)
  have power := pow_le_pow_left₀ (le_trans (by norm_num) hs : 0 ≤ s) bound 3
  rw [mul_pow,← Real.exp_nat_mul] at power
  norm_num at power
  have size : s^(5/2:ℝ)+1 ≤ 16*Real.exp (3*(A*d)) := by
    nlinarith [Real.one_le_exp (by positivity : 0 ≤ 3*(A*d))]
  have two : (2:ℝ)^d ≤ Real.exp d := by
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith [Real.exp_one_gt_d9] : (2:ℝ)≤Real.exp 1) d
  have third : (d:ℝ) ≤ 3*((d/2:ℕ):ℝ) := by exact_mod_cast (show d ≤ 3*(d/2) by omega)
  calc
    _ ≤ (16*Real.exp (3*(A*d)))*Real.exp d*(Real.exp (-(12*(A+2))))^(d/2) :=
      mul_le_mul (mul_le_mul size two (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) base _) (by positivity) (by positivity)
    _ = 16*Real.exp (3*(A*d)+d+(d/2:ℕ)*(-(12*(A+2)))) := by rw [← Real.exp_nat_mul,Real.exp_add,Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith only [third,mul_le_mul_of_nonneg_right third hA,mul_nonneg hA dr.le,dr]

/-- Uniform o(1) probability of returning within the test radius plus the
time-dependent approximation error. This permits the full small-monitor
band s ≤ 2 exp(A d), for every fixed A. -/
theorem small_route_late_return.{u} {A h ε : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → Space d},
      StandardBrownianMotion B P → ∀ (v x : Space d) {s σ : ℝ}, σ ∈ Icc 0.1 0.4 →
      Real.exp (h*d) ≤ s → s ≤ 2*Real.exp (A*d) → ∀ S : ℕ,
      P.real {w | ∃ j : ℕ, s^2 ≤ j ∧ j ≤ S ∧ ‖v+σ • B j w-x‖ ≤ 2*s+(j:ℝ)^(2/5:ℝ)} ≤ ε := by
  have decay (b : ℝ) (hb : 0 < b) : Tendsto (fun d : ℕ => Real.exp (-b*d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_nhds (x := -b)).neg_mul_atTop (neg_lt_zero.mpr hb) tendsto_natCast_atTop_atTop)
  have left := (decay 1 (by norm_num)).eventually (gt_mem_nhds (show 0 < ε/32 by positivity))
  have right := (decay (5*h) (by positivity)).eventually (gt_mem_nhds (show 0 < ε/(4*60^30) by positivity))
  filter_upwards [small_route_sum_decay A hA,left,right,eventually_ge_atTop 30] with d small hleft hright hd
  intro Ω _ P B hB v x s σ hσ hlo hhi S
  let := hB.gaussian.isProbabilityMeasure
  have s₁ : 1 ≤ s := (Real.one_le_exp (mul_nonneg hh.le (Nat.cast_nonneg d))).trans hlo
  have sp : 0 < s := by linarith
  let k := ⌊s^(5/2:ℝ)⌋₊
  let I := (Finset.range (k+1)).filter fun j : ℕ => s^2 ≤ (j:ℝ)
  let E (j : ℕ) := {w | ‖v+σ • B j w-x‖ ≤ 3*s}
  let F := {w | ∃ j : ℕ, k < j ∧ j ≤ S ∧ ‖v+σ • B j w-x‖ ≤ 3*(j:ℝ)^(2/5:ℝ)}
  have each (j) (hj : j ∈ I) := small_route_ball_at (by omega : 0<d) hB v x sp hσ (Finset.mem_filter.mp hj).2
  have hsum := (measureReal_biUnion_finset_le (μ := P) I E).trans (Finset.sum_le_sum each)
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have card : (I.card:ℝ) ≤ s^(5/2:ℝ)+1 := by
    have hj : I.card ≤ k+1 := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    have h := Nat.cast_le (α := ℝ).mpr hj
    push_cast at h
    exact h.trans (add_le_add (Nat.floor_le (by positivity : 0 ≤ s^(5/2:ℝ))) le_rfl)
  have e₁ : P.real (⋃ j ∈ I, E j) ≤ 16*Real.exp (-(d:ℝ)) := by
    apply hsum.trans ((mul_le_mul_of_nonneg_right card (by positivity)).trans ?_)
    simpa only [mul_assoc] using small s s₁ hhi
  have e₂ := euclidean_brownian_expanding_ball_after_radius hd hB.gaussian hB.mean hB.covariance hB.continuous_paths
    v x (by norm_num : (0:ℝ)<0.1) hσ.1 (by norm_num : (0:ℝ)≤3) s₁ S
  have late : s^(-(5:ℝ)) ≤ Real.exp (-(5*h)*d) := by
    apply (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hlo (by norm_num : -(5:ℝ)≤0)).trans_eq
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]; congr 1; ring
  have eF : P.real F ≤ 2*60^30*Real.exp (-(5*h)*d) := by
    apply e₂.trans
    norm_num only [show 2*(3:ℝ)/0.1=60 by norm_num]
    exact mul_le_mul_of_nonneg_left late (by positivity)
  have eq : (s^(5/2:ℝ))^(2/5:ℝ) = s := by rw [← Real.rpow_mul sp.le]; norm_num
  have sub : {w | ∃ j : ℕ, s^2 ≤ j ∧ j ≤ S ∧ ‖v+σ • B j w-x‖ ≤ 2*s+(j:ℝ)^(2/5:ℝ)} ⊆ (⋃ j ∈ I, E j) ∪ F := by
    rintro w ⟨j,low,high,hit⟩
    by_cases early : j ≤ k
    · have jle := (Nat.cast_le (α := ℝ).mpr early).trans (Nat.floor_le (by positivity : 0 ≤ s^(5/2:ℝ)))
      have rle := (Real.rpow_le_rpow (Nat.cast_nonneg _) jle (by norm_num : (0:ℝ)≤2/5)).trans_eq eq
      exact Or.inl (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),low⟩,show _ ≤ 3*s by linarith⟩)
    · have jgt : s^(5/2:ℝ) < j := (Nat.floor_lt (by positivity)).mp (lt_of_not_ge early)
      have rge := Real.rpow_le_rpow (by positivity) jgt.le (by norm_num : (0:ℝ)≤2/5)
      rw [eq] at rge
      exact Or.inr ⟨j,lt_of_not_ge early,high,by linarith⟩
  apply ((measureReal_mono (μ := P) sub).trans (measureReal_union_le ..)).trans
  change Real.exp (-1*(d:ℝ)) < ε/32 at hleft
  rw [neg_one_mul] at hleft
  change Real.exp (-(5*h)*d) < ε/(4*60^30) at hright
  linarith

end Capacity.Paper62
