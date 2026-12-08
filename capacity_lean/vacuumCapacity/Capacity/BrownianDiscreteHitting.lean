import Capacity.DiscreteFirstHit
import Capacity.BrownianCubeBounds
import Capacity.KernelSeries

/-! A first-hit charging estimate for integer Brownian observations.
Every stochastic estimate below is derived from the Gaussian Brownian
law and deterministic-time independence. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {B : Fin d → ℝ≥0 → Ω → ℝ}

theorem brownian_cube_hit_block_bound
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (a b : ℕ)
    (hbudget : 2 * (d : ℝ) * ((b : ℝ) - a) ≤ r ^ 2) :
    P.real {ω | ∃ n : ℕ, a ≤ n ∧ n ≤ b ∧
      (fun i ↦ B i n ω) ∈ coordinateCube z r} ≤
      2 * P.real {ω | (fun i ↦ B i b ω) ∈ coordinateCube z (2 * r)} := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let X : ℕ → Ω → (Fin d → ℝ) := fun n ω i ↦ B i n ω
  let G : ℕ → Set Ω := fun n ↦ {ω | (fun i ↦ B i b ω - B i n ω) ∈ coordinateCube 0 r}
  have hXm n : Measurable (X n) := measurable_pi_lambda _ fun i ↦ hBm i n
  have hGm n : MeasurableSet (G n) :=
    (measurable_pi_lambda _ (fun i ↦ (hBm i b).sub (hBm i n))) (coordinateCube_measurable 0 r)
  have hcharge n (hn : n ≤ b) :
      (1 / 2 : ℝ) * P.real (discreteFirstHitCell X (coordinateCube z r) a n) ≤
      P.real (discreteFirstHitCell X (coordinateCube z r) a n ∩ G n) := by
    by_cases han : a ≤ n
    · let t : ℝ≥0 := n
      let Δ : ℝ≥0 := (b : ℝ≥0) - t
      let V : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω ↦ B i (t + s) ω - B i t ω
      have hnb : t ≤ (b : ℝ≥0) := by change (n : ℝ≥0) ≤ (b : ℝ≥0); exact_mod_cast hn
      have ht : t + Δ = (b : ℝ≥0) := add_tsub_cancel_of_le hnb
      have hVm i s : Measurable (V i s) := (hBm i _).sub (hBm i _)
      have hlo := brownian_cube_endpoint_lower (hB.shift t) hVm Δ hr
      change 1 - (d : ℝ) * Δ / r ^ 2 ≤ P.real {ω | (fun i ↦ V i Δ ω) ∈ coordinateCube 0 r} at hlo
      have he : {ω | (fun i ↦ V i Δ ω) ∈ coordinateCube 0 r} = G n := by
        simp only [V, ht, t, G]
      rw [he] at hlo
      have htime : (Δ : ℝ) = (b : ℝ) - n := by
        simpa only [Δ, t, NNReal.coe_natCast] using NNReal.coe_sub hnb
      have hhalf : (1 / 2 : ℝ) ≤ P.real (G n) := by
        apply le_trans _ hlo
        rw [htime]
        have hsmall : (d : ℝ) * ((b : ℝ) - n) / r ^ 2 ≤ 1 / 2 := by
          apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
          have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
          nlinarith [mul_le_mul_of_nonneg_left hanR (Nat.cast_nonneg d)]
        linarith
      have hCp : MeasurableSet[brownianFamilyPast B t]
          (discreteFirstHitCell X (coordinateCube z r) a n) := by
        let : MeasurableSpace Ω := brownianFamilyPast B t
        apply discreteFirstHitCell_measurable (coordinateCube_measurable z r) a n
        intro k hk
        exact measurable_pi_lambda _ fun i ↦ brownianFamilyPast_eval
          (by change (k : ℝ≥0) ≤ (n : ℝ≥0); exact_mod_cast hk) i
      let mf := MeasurableSpace.comap (fun ω (q : Fin d × ℝ≥0) ↦ V q.1 q.2 ω) inferInstance
      have hGp : MeasurableSet[mf] (G n) := by
        rw [← he]
        apply (measurable_pi_lambda _ (fun i ↦
          (measurable_pi_apply (i, Δ)).comp
            (comap_measurable (fun ω (q : Fin d × ℝ≥0) ↦ V q.1 q.2 ω))))
          (coordinateCube_measurable 0 r)
      have hind := (hB.indep_future_past (mΩ := mΩ) t).meas_inter hGp hCp
      have hprod : P.real (discreteFirstHitCell X (coordinateCube z r) a n ∩ G n) =
          P.real (G n) * P.real (discreteFirstHitCell X (coordinateCube z r) a n) := by
        rw [inter_comm]
        change (P (G n ∩ _)).toReal = _
        rw [hind, ENNReal.toReal_mul]
        rfl
      rw [hprod]
      exact mul_le_mul_of_nonneg_right hhalf measureReal_nonneg
    · have he : discreteFirstHitCell X (coordinateCube z r) a n = ∅ := by
        ext ω
        simp [discreteFirstHitCell, han]
      simp [he]
  have hsub n (_hn : n ≤ b) : discreteFirstHitCell X (coordinateCube z r) a n ∩ G n ⊆
      {ω | (fun i ↦ B i b ω) ∈ coordinateCube z (2 * r)} := by
    intro ω hω i
    have hfirst := hω.1.2.1 i
    have hlast := hω.2 i
    change |B i n ω - z i| ≤ r at hfirst
    change |B i b ω - B i n ω - 0| ≤ r at hlast
    change |B i b ω - z i| ≤ 2 * r
    calc
      _ = |(B i b ω - B i n ω) + (B i n ω - z i)| := by congr 1; ring
      _ ≤ |B i b ω - B i n ω| + |B i n ω - z i| := abs_add_le _ _
      _ ≤ 2 * r := by simpa only [sub_zero, ← two_mul] using add_le_add hlast hfirst
  have h := discrete_first_hit_endpoint_charge (P := P) (coordinateCube_measurable z r)
    a b hXm {ω | (fun i ↦ B i b ω) ∈ coordinateCube z (2 * r)} G hGm hcharge hsub
  dsimp only [X] at h
  linarith

end Capacity
