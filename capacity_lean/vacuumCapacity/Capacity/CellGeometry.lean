import Capacity.Definitions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Exact volume and a unit-ball cover of the closed capacity cells, also when the mesh is < 1. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Capacity

def closedCube {d : ℕ} (c : Space d) (δ : ℝ) : Set (Space d) :=
  {z | ∀ i, |z i - c i| ≤ δ / 2}

theorem closedCube_measurable {d : ℕ} (c : Space d) (δ : ℝ) :
    MeasurableSet (closedCube c δ) := by
  simp only [closedCube, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const

theorem closedCube_volume {d : ℕ} (c : Space d) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (closedCube c δ) = ENNReal.ofReal (δ ^ d) := by
  let lo : Fin d → ℝ := fun i => c i - δ / 2
  let hi : Fin d → ℝ := fun i => c i + δ / 2
  have hset : closedCube c δ = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc lo hi := by
    ext z
    simp only [closedCube, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def]
    constructor
    · intro hz
      constructor <;> intro i <;> have h := abs_le.mp (hz i) <;> dsimp [lo, hi] <;> linarith
    · intro hz i
      have h₁ := hz.1 i
      have h₂ := hz.2 i
      dsimp [lo, hi] at h₁ h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  have hdiff (i : Fin d) : hi i - lo i = δ := by dsimp [lo, hi]; ring
  simp_rw [hdiff]
  simp [← ENNReal.ofReal_pow hδ]

def CubeCoverIndex (d : ℕ) (δ : ℝ) := Fin d → Fin (⌊δ⌋₊ + 1)

def cubeCoverCenter {d : ℕ} (c : Space d) (δ : ℝ) (j : CubeCoverIndex d δ) : Space d :=
  WithLp.toLp 2 (fun i => c i - δ / 2 + (j i : ℕ) + 1 / 2)

theorem dist_lt_sqrt_dim_of_coordinates {d : ℕ} (hd : 0 < d) {z c : Space d}
    (hcoord : ∀ i, |z i - c i| ≤ (1 / 2 : ℝ)) : dist z c < Real.sqrt d := by
  have hsum : (∑ i : Fin d, dist (z i) (c i) ^ 2) ≤ (d : ℝ) / 4 := by
    calc
      _ ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.dist_eq]
        have hi := hcoord i
        have hnonneg := abs_nonneg (z i - c i)
        nlinarith
      _ = _ := by simp; ring
  rw [← PiLp.dist_sq_eq_of_L2] at hsum
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
  have hsqrtpos := Real.sqrt_pos.mpr hdreal
  have hdist := dist_nonneg (x := z) (y := c)
  nlinarith

theorem closedCube_subset_ball_cover {d : ℕ} (hd : 0 < d) (c : Space d) (δ : ℝ) :
    closedCube c δ ⊆ ⋃ j : CubeCoverIndex d δ, Metric.ball (cubeCoverCenter c δ j) (Real.sqrt d) := by
  intro z hz
  have hu (i : Fin d) : 0 ≤ z i - c i + δ / 2 ∧ z i - c i + δ / 2 ≤ δ := by
    have h := abs_le.mp (hz i)
    constructor <;> linarith
  let j : CubeCoverIndex d δ := fun i =>
    ⟨⌊z i - c i + δ / 2⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hu i).2)⟩
  apply Set.mem_iUnion.mpr
  refine ⟨j, dist_lt_sqrt_dim_of_coordinates hd ?_⟩
  intro i
  have hlo := Nat.floor_le (hu i).1
  have hhi := Nat.lt_floor_add_one (z i - c i + δ / 2)
  change |z i - (c i - δ / 2 + (⌊z i - c i + δ / 2⌋₊ : ℝ) + 1 / 2)| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem measure_closedCube_le_ball_bound {d : ℕ} (hd : 0 < d)
    (ν : Measure (Space d)) (c : Space d) (δ : ℝ) (K : ℝ≥0∞)
    (hball : ∀ y, ν (Metric.ball y (Real.sqrt d)) ≤ K) :
    ν (closedCube c δ) ≤ ((⌊δ⌋₊ + 1) ^ d : ℕ) * K := by
  let : Fintype (CubeCoverIndex d δ) := inferInstanceAs (Fintype (Fin d → Fin (⌊δ⌋₊ + 1)))
  calc
    _ ≤ ν (⋃ j : CubeCoverIndex d δ, Metric.ball (cubeCoverCenter c δ j) (Real.sqrt d)) :=
      measure_mono (closedCube_subset_ball_cover hd c δ)
    _ ≤ ∑ j : CubeCoverIndex d δ, ν (Metric.ball (cubeCoverCenter c δ j) (Real.sqrt d)) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : CubeCoverIndex d δ, K := Finset.sum_le_sum (fun j _ => hball _)
    _ = _ := by
      change (∑ _j : Fin d → Fin (⌊δ⌋₊ + 1), K) = _
      simp [nsmul_eq_mul]

namespace Parameters

theorem cell_measurable {d : ℕ} (p : Parameters d) (k : GridIndex d) :
    MeasurableSet (p.cell k) := closedCube_measurable _ _

theorem cell_volume {d : ℕ} (p : Parameters d) (hδ : 0 ≤ p.delta) (k : GridIndex d) :
    volume (p.cell k) = ENNReal.ofReal (p.delta ^ d) := closedCube_volume _ hδ

end Parameters
end Capacity
