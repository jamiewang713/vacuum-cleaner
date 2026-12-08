import Paper62.VariancePropagation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The infinite dyadic variance limit on page 26, with the tail
starting at each post-base slab. -/
noncomputable section
open Filter
open scoped Topology
namespace Capacity.Paper62

theorem dyadic_variance_limit (V : ℕ → ℝ) (pos : ∀ n, 0≤V n) {N : ℕ} (np : 0<N) {a : ℝ} (ap : a≤1/4)
    (join : ∀ p q : ℕ, N<p+q → |Real.sqrt (V (p+q))-Real.sqrt (V p+V q)|≤2*((p+q:ℕ):ℝ)^a) :
    let β (m : ℕ) := Real.sqrt (V m/m)
    ∃ l : ℝ, Tendsto (fun k : ℕ => β (2^k*N)) atTop (𝓝 l) ∧
      ∀ k : ℕ, |β (2^k*N)-l|≤16*((2^k*N:ℕ):ℝ)^(a-1/2) := by
  intro β
  let f (k : ℕ) := β (2^k*N)
  let err (k : ℕ) := 16*((2^k*N:ℕ):ℝ)^(a-1/2)
  have pair (k j : ℕ) (kj : k≤j) : dist (f k) (f j)≤err k := by
    let m := 2^k*N
    let s := j-k
    have ms : 2^s*m=2^j*N := by dsimp only [m]; rw [← mul_assoc,← pow_add,show s+k=j by dsimp only [s]; omega]
    have mp : 0<m := Nat.mul_pos (by positivity) np
    have nm : N≤m := Nat.le_mul_of_pos_left _ (by positivity)
    have tail := dyadic_coefficient_variation V pos mp ap
      (fun p q hi (_ : p+q≤2^s*m) => join p q (nm.trans_lt hi)) s le_rfl
    have tri := dist_le_range_sum_dist (fun i : ℕ => β (2^i*m)) s
    simp only [pow_zero,one_mul,ms] at tri
    change dist (β m) (β (2^j*N))≤_
    apply tri.trans
    simpa only [Real.dist_eq,abs_sub_comm] using tail
  have grow : Tendsto (fun k : ℕ => ((2^k*N:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right (2^k) np) (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  have small : Tendsto err atTop (𝓝 0) := by
    have lim := (tendsto_rpow_neg_atTop (show 0<1/2-a by linarith only [ap])).comp grow
    simpa only [err,Function.comp_def,show -(1/2-a)=a-1/2 by ring,mul_zero] using lim.const_mul 16
  have cauchy : CauchySeq f := by
    apply Metric.cauchySeq_iff'.mpr
    intro e ep
    obtain ⟨K,sm⟩ := eventually_atTop.mp (small.eventually_lt_const ep)
    exact ⟨K,fun j hj => (dist_comm ..).le.trans_lt ((pair K j hj).trans_lt (sm K le_rfl))⟩
  obtain ⟨l,lim⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨l,lim,?_⟩
  intro k
  change dist (f k) l≤err k
  apply le_of_tendsto (tendsto_const_nhds.dist lim)
  filter_upwards [eventually_ge_atTop k] with j hj
  exact pair k j hj

end Capacity.Paper62

