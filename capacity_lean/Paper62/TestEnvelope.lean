import Paper62.RouteComparison

/-! Passing from bounds at individual horizons to the local envelope on the same law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Capacity.Paper62

theorem test_envelope_of_prefix_tails {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    (P : Measure Z) (X : Z → ℕ → E) {u S : ℕ} (up : 0 < u) (stop : u ≤ S)
    (large : 10^8 ≤ Real.log u)
    (tail : ∀ n : ℕ, u ≤ n → n ≤ S →
      P {z | ∃ j ≤ n, 10^11*(n:ℝ)^(0.48:ℝ) < ‖X z j‖} ≤
        ENNReal.ofReal (1000*Real.exp (-(Real.log n)^2/6400000))) :
    P {z | ∃ j ≤ S, 10^11*((max u j:ℕ):ℝ)^(0.48:ℝ) < ‖X z j‖} ≤
      ENNReal.ofReal ((1000*∑' j : ℕ, ((j:ℝ)^2)⁻¹)*Real.exp (-(Real.log u)^2/12800000)) := by
  let I := Finset.Icc u S
  let bad (n : ℕ) := {z | ∃ j ≤ n, 10^11*(n:ℝ)^(0.48:ℝ) < ‖X z j‖}
  have each (n) (hn : n ∈ I) : P (bad n) ≤ ENNReal.ofReal
      (1000*Real.exp (-(Real.log u)^2/12800000)*((n:ℝ)^2)⁻¹) := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (up.trans_le lo)
    have order := Real.log_le_log (Nat.cast_pos.mpr up) (Nat.cast_le.mpr lo : (u:ℝ) ≤ n)
    have sq := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log u) order 2
    apply (tail n lo hi).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc,← Real.exp_log (show 0 < ((n:ℝ)^2)⁻¹ by positivity),← Real.exp_add,Real.log_inv,Real.log_pow]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    push_cast
    nlinarith only [sq,mul_nonneg (show 0 ≤ Real.log n-25600000 by linarith) (show 0 ≤ Real.log n by linarith)]
  have sub : {z | ∃ j ≤ S, 10^11*((max u j:ℕ):ℝ)^(0.48:ℝ) < ‖X z j‖} ⊆ ⋃ n ∈ I, bad n := by
    rintro z ⟨j,hj,hit⟩
    exact mem_iUnion₂.mpr ⟨max u j,Finset.mem_Icc.mpr ⟨le_max_left ..,max_le stop hj⟩,j,le_max_right ..,hit⟩
  apply ((measure_mono sub).trans ((measure_biUnion_finset_le I bad).trans (Finset.sum_le_sum each))).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have summ := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).sum_le_tsum I (fun _ _ => by positivity)
  exact (mul_le_mul_of_nonneg_left summ (by positivity : 0 ≤ 1000*Real.exp (-(Real.log u)^2/12800000))).trans_eq (by ring)

end Capacity.Paper62
