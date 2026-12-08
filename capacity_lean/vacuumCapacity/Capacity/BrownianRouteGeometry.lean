import Capacity.BrownianRouteBlocks

/-! Spatial consequences of the actual three-block Brownian event.
The initial endpoint error is retained throughout the later blocks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

theorem euclidean_box_norm_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {w : ℝ} (hw : 0 ≤ w) (hbox : ∀ i, |v i| ≤ w) :
    ‖v‖ ≤ w * Real.sqrt (d : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ w * Real.sqrt (d : ℝ))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    _ ≤ ∑ _i : Fin d, w ^ 2 := Finset.sum_le_sum (fun i _ ↦ by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hbox i) 2
      simpa only [sq_abs] using h)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem euclideanRouteBlocks_late_target_margin
    {d : ℕ} {Ω : Type*} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {σ r ρ w R : ℝ} {start center target v : EuclideanSpace ℝ (Fin d)}
    {n₀ N H : ℕ} {ω : Ω} (hw : 0 ≤ w)
    (hω : ω ∈ euclideanRouteBlocks V σ start center target v r ρ w R n₀ N H)
    {n : ℕ} (hn : n₀ + N ≤ n) (hnH : n ≤ H) :
    dist (start + σ • V n ω) target ≤ r + w * Real.sqrt (d : ℝ) + R / 8 := by
  rcases hω with ⟨⟨hpush, haccess⟩, hconf⟩
  let k := n - (n₀ + N)
  have hk : k ≤ H := by dsimp [k]; omega
  have htime : ((n₀ + N : ℕ) : ℝ≥0) + (k : ℝ≥0) = (n : ℝ≥0) := by
    exact_mod_cast (Nat.add_sub_of_le hn)
  have he := hconf k hk
  rw [htime] at he
  have hbox : ‖start + v + σ • (V ((n₀ : ℝ≥0) + N) ω - V n₀ ω) - target‖ ≤
      w * Real.sqrt (d : ℝ) := euclidean_box_norm_le _ hw haccess.1
  have hNtime : (n₀ : ℝ≥0) + N = ((n₀ + N : ℕ) : ℝ≥0) := by push_cast; rfl
  rw [hNtime] at hbox
  have heq : start + σ • V n ω - target =
      (σ • V n₀ ω - v) +
      (start + v + σ • (V (n₀ + N : ℕ) ω - V n₀ ω) - target) +
      σ • (V n ω - V (n₀ + N : ℕ) ω) := by module
  rw [dist_eq_norm, heq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hpush hbox)) he)

theorem euclideanRouteBlocks_geometry
    {d : ℕ} {Ω : Type*} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {σ r ρ w R : ℝ} {start center target v : EuclideanSpace ℝ (Fin d)}
    {n₀ N H : ℕ} {ω : Ω} (hw : 0 ≤ w) (hρ : 13 * r ≤ ρ)
    (hsep : 13 * r + w * Real.sqrt (d : ℝ) + R / 8 < dist target center)
    (hinner : ‖target‖ + r + w * Real.sqrt (d : ℝ) + R / 8 ≤ R / 2)
    (hω : ω ∈ euclideanRouteBlocks V σ start center target v r ρ w R n₀ N H) :
    (∀ n : ℕ, n₀ ≤ n → n ≤ H → 12 * r < dist (start + σ • V n ω) center) ∧
    (∀ n : ℕ, n₀ + N ≤ n → n ≤ H → ‖start + σ • V n ω‖ ≤ R / 2) := by
  have hlate n hn hnH := euclideanRouteBlocks_late_target_margin hw hω (n := n) hn hnH
  constructor
  · intro n hn hnH
    by_cases hmid : n ≤ n₀ + N
    · let k := n - n₀
      have hk : k ≤ N := by dsimp [k]; omega
      have htime : (n₀ : ℝ≥0) + (k : ℝ≥0) = (n : ℝ≥0) := by
        exact_mod_cast (Nat.add_sub_of_le hn)
      have havoid := hω.1.2.2 k hk
      change ρ < ‖start + v + σ • (V ((n₀ : ℝ≥0) + k) ω - V n₀ ω) - center‖ at havoid
      rw [htime] at havoid
      let z := start + v + σ • (V n ω - V n₀ ω)
      have hz : ρ < dist z center := by simpa only [dist_eq_norm, z] using havoid
      have herr : dist z (start + σ • V n ω) ≤ r := by
        rw [dist_eq_norm]
        have he : z - (start + σ • V n ω) = -(σ • V n₀ ω - v) := by dsimp [z]; module
        rw [he, norm_neg]
        exact hω.1.1
      have htriangle := dist_triangle z (start + σ • V n ω) center
      linarith
    · have hdist := hlate n (by omega : n₀ + N ≤ n) hnH
      have htriangle := dist_triangle target (start + σ • V n ω) center
      rw [dist_comm target (start + σ • V n ω)] at htriangle
      linarith
  · intro n hn hnH
    have hdist := hlate n hn hnH
    have htriangle := dist_triangle (start + σ • V n ω) target 0
    simp only [dist_zero_right] at htriangle
    linarith

end Capacity
