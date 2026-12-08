import Paper62.BufferedGridGeometry
import Paper62.EscapeDyadicIntegral

/-! The dimension and radius costs in the buffered dyadic sum. The
exponential contains an absolute numerical constant. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem buffered_dyadic_depth {d : ℕ} (hd : 0 < d) (x : Space d) {r : ℝ} (hr : 20 ≤ r) :
    ∃ J : ℕ, dyadic J * (capacityGrid x r).card ≤ 1 ∧
      (J:ℝ) ≤ 48*(d:ℝ)^2*Real.log (2*r) := by
  let v : ℝ := (capacityGrid x r).card
  obtain ⟨J,rem,hJ⟩ := escape_dyadic_depth (show 0 ≤ v from Nat.cast_nonneg _)
  refine ⟨J,rem,hJ.trans ?_⟩
  let L := Real.log (2*r)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt (d:ℝ) ≤ d := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg d),sq_nonneg (Real.sqrt d-1)]
  have hbase : (1:ℝ) ≤ 10*d*r := by nlinarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ r by linarith)]
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 4) (show 4 ≤ 2*r by linarith)
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at h
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hvol : v ≤ (10*d*r)^d := (capacityGrid_card_le x (show 0 ≤ r by linarith)).trans
    (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ r by linarith)]) _)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hl := Real.log_le_log (show 0 < 2+v by linarith)
    (show 2+v ≤ 3*(10*d*r)^d by linarith [one_le_pow₀ hbase (n := d)])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_mul (by positivity) (by linarith : r ≠ 0)] at hl
  have ha : Real.log (10*(d:ℝ)) ≤ 10*d := by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<10*d)]
  have hlr : Real.log r ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hh := mul_le_mul_of_nonneg_left (add_le_add ha hlr) (Nat.cast_nonneg (α := ℝ) d)
  have hs₁ : (1:ℝ) ≤ (d:ℝ)^2 := one_le_pow₀ hd'
  have hs₂ : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) d)]
  change 3*(1+Real.log (2+v)) ≤ 48*(d:ℝ)^2*L
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
    mul_le_mul_of_nonneg_left hL (sq_nonneg (d:ℝ)),mul_le_mul_of_nonneg_right hs₂ (show 0 ≤ L by linarith)]

theorem buffered_dimension_factor {d : ℕ} (hd : 0 < d) :
    4000*(d:ℝ)^2*(34*d)^d ≤ Real.exp (20*d*Real.log (2*d)) := by
  let t : ℝ := 2*d
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht : 2 ≤ t := by dsimp [t]; linarith
  have h₀ : 4000*(d:ℝ)^2 ≤ t^(14*d) := calc
    _ ≤ (2:ℝ)^12*t^2 := by dsimp [t]; norm_num; nlinarith [sq_nonneg (d:ℝ)]
    _ ≤ t^12*t^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht _) (sq_nonneg t)
    _ = t^14 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have h₁ : (34*(d:ℝ))^d ≤ t^(6*d) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (2:ℝ)^5*t := by dsimp [t]; norm_num; linarith
      _ ≤ t^5*t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht _) (by linarith)
      _ = _ := by ring
  calc
    _ ≤ t^(14*d)*t^(6*d) := mul_le_mul h₀ h₁ (by positivity) (pow_nonneg (by linarith) _)
    _ = t^(20*d) := by rw [← pow_add]; congr 1; omega
    _ = _ := by
      have he := Real.exp_nat_mul (Real.log t) (20*d)
      rw [Real.exp_log (by linarith)] at he
      simpa [t] using he.symm

theorem buffered_capacity_of_levels {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg)
    (D U : Set (Space d)) (x : Space d) (r : ℝ) (A : Set (Space d)) (m H J : ℕ) {b : ℝ}
    (levels : ∀ j < J,
      (((capacityGrid x r).filter (fun k => capacityGridPoint k ∈ cthickening 1 A ∧
        ENNReal.ofReal (dyadic (j+1)) ≤ bufferedEscapeProbability μ cfg D U (ball x (3*r)) A m H (capacityGridPoint k))).card:ℝ)
        ≤ b/dyadic (j+1)) :
    bufferedEscapeCapacity μ cfg D U x r A m H ≤ ENNReal.ofReal (dyadic J*(capacityGrid x r).card + 2*J*b) := by
  let S := capacityGrid x r
  let q (k : GridIndex d) := bufferedEscapeProbability μ cfg D U (ball x (3*r)) A m H (capacityGridPoint k)
  let f k := if capacityGridPoint k ∈ cthickening 1 A then (q k).toReal else 0
  have hq k : q k ≤ 1 := by
    let := hp.greedyLaw_isProbabilityMeasure (capacityGridPoint k)
    exact prob_le_one (μ := poissonGreedyLaw μ cfg (capacityGridPoint k))
  have htop k := (lt_of_le_of_lt (hq k) ENNReal.one_lt_top).ne
  have hf k : f k ≤ 1 := by
    unfold f
    split_ifs
    · exact (ENNReal.toReal_mono ENNReal.one_ne_top (hq k)).trans_eq (by simp)
    · norm_num
  have hn k : 0 ≤ f k := by dsimp [f]; split_ifs <;> positivity
  have hs := finite_capacity_of_levels S f (w := 1) (A := b) (B := 0) (by norm_num) le_rfl (fun k _ => hf k) J (by
    intro j hj
    have eq : S.filter (fun k => dyadic (j+1) ≤ f k) =
        S.filter (fun k => capacityGridPoint k ∈ cthickening 1 A ∧ ENNReal.ofReal (dyadic (j+1)) ≤ q k) := by
      apply Finset.filter_congr
      intro k _
      by_cases hk : capacityGridPoint k ∈ cthickening 1 A
      · simp only [f,if_pos hk,hk,true_and,ENNReal.ofReal_le_iff_le_toReal (htop k)]
      · simp only [f,if_neg hk,hk,false_and,iff_false,not_le]
        exact dyadic_pos _
    simpa only [levelMass,one_mul,eq,add_zero] using (show
      (((S.filter fun k => capacityGridPoint k ∈ cthickening 1 A ∧ ENNReal.ofReal (dyadic (j+1)) ≤ q k).card):ℝ) ≤ b/dyadic (j+1)
        from levels j (Finset.mem_range.mp hj)))
  have eq : bufferedEscapeCapacity μ cfg D U x r A m H = ENNReal.ofReal (∑ k ∈ S, f k) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hn k)]
    apply Finset.sum_congr rfl
    intro k _
    change (if capacityGridPoint k ∈ cthickening 1 A then q k else 0) = ENNReal.ofReal (f k)
    by_cases hk : capacityGridPoint k ∈ cthickening 1 A
    · simp only [f,if_pos hk,ENNReal.ofReal_toReal (htop k)]
    · simp only [f,if_neg hk,ENNReal.ofReal_zero]
  rw [eq]
  exact ENNReal.ofReal_le_ofReal (by simpa using hs)

end Capacity.Paper62
