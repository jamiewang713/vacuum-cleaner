import Paper62.FreeVolumeTail
import Paper62.RetainedCubes
import Paper62.LastExitCut

/-! The early discarded mass and the retained cube at the last exit in Proposition 6.3. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal
namespace Capacity.Paper62

/-- Uniform over fixed histories, pay once for a prefix of q fresh searches from its unit
thickening. This keeps every landing through q inside the outer history buffer. -/
theorem heavy_ball_early_discard {d q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0<d)
    {A : Set (Space d)} {ℓ : ℝ} (width : 1≤ℓ)
    (size : (q:ℝ)*(unitVolumeRadius d*(2*(q:ℝ))^((d:ℝ)⁻¹)) ≤ ℓ-1)
    {v : Space d} (start : v∈cthickening 1 A) :
    poissonGreedyLaw μ cfg v {Z | ∃ i≤q, Z i∉cthickening ℓ A} ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)*q))) := by
  have mE : MeasurableSet {Z : Path d | ∃ i≤q, Z i∉cthickening ℓ A} := by
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i ≤ q
    · simp only [hi, true_and]
      change MeasurableSet (((fun Z : Path d => Z i) ⁻¹' cthickening ℓ A)ᶜ)
      exact (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply i)).compl
    · simp [hi]
  rw [poissonGreedyLaw,Measure.map_apply (measurable_greedyPath hc measurable_const) mE]
  apply (measure_mono ?_).trans (free_volume_tail hp hc hd v q)
  rintro w ⟨i,hi,away⟩
  by_contra! fail
  have small : freshVolumeSum (cfg w).1 v q ≤ 2*q := le_of_not_gt fail
  have fv : 0 ≤ freshVolumeSum (cfg w).1 v q := by rw [freshVolumeSum_eq hd]; exact measureReal_nonneg
  have pow := Real.rpow_le_rpow fv small (inv_nonneg.mpr (Nat.cast_nonneg d))
  have bound := (displacement_le_freshVolumeSum hd (cfg w).1 v hi).trans
    ((mul_le_mul (Nat.cast_le.mpr hi) (mul_le_mul_of_nonneg_left pow (unitVolumeRadius_pos d).le)
      (mul_nonneg (unitVolumeRadius_pos d).le (Real.rpow_nonneg fv _)) (Nat.cast_nonneg q)).trans size)
  apply away
  rw [show ℓ=(ℓ-1)+1 by ring]
  apply cthickening_cthickening_subset (sub_nonneg.mpr width) zero_le_one A
  exact mem_cthickening_of_dist_le _ v (ℓ-1) _ start ((dist_comm ..).le.trans bound)

theorem heavy_ball_early_discard_mass {d q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0<d)
    {A : Set (Space d)} {ℓ : ℝ} (width : 1≤ℓ)
    (size : (q:ℝ)*(unitVolumeRadius d*(2*(q:ℝ))^((d:ℝ)⁻¹)) ≤ ℓ-1) (x : Space d) (s : ℝ) :
    let E := cthickening 1 A ∩ ball x s
    ∫⁻ v in E, poissonGreedyLaw μ cfg v {Z | ∃ i≤q, Z i∉cthickening ℓ A} ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)*q)))*volume E := by
  intro E
  rw [← setLIntegral_const]
  exact setLIntegral_mono' (isClosed_cthickening.measurableSet.inter measurableSet_ball) fun _ hv =>
    heavy_ball_early_discard hp hc hd width size hv.1

/-- A short jump immediately after a visit to the outer history buffer identifies an actual
retained cell of the prescribed mesh. -/
theorem heavy_ball_last_cut_cube {d : ℕ} (hd : 0<d) {A : Set (Space d)} (nonempty : A.Nonempty)
    {x v w : Space d} {s ℓ : ℝ} (lp : 0<ℓ) (radii : ℓ≤s) (source : v ∈ ball x (1.5*s))
    (inside : v ∈ cthickening ℓ A) (outside : w ∉ cthickening ℓ A) (short : dist v w≤ℓ/100) :
    let k := bufferedCubeIndex ℓ v
    v ∈ bufferedCube ℓ k ∧ infDist v A ∈ Icc (0.99*ℓ) ℓ ∧ k ∈ retainedCubeIndices x s ℓ A := by
  intro k
  have mem : v ∈ bufferedCube ℓ k := (mem_bufferedCube ..).mpr rfl
  have center := (bufferedCube_geometry hd lp).2.2 k mem
  change dist v (bufferedCubeCenter ℓ k)<ℓ/100 at center
  have inward : infDist v A ≤ ℓ := (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top nonempty) lp.le).mp inside
  have outward : ℓ < infDist w A := lt_of_not_ge fun h => outside
    ((ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top nonempty) lp.le).mpr h)
  have lower := infDist_le_infDist_add_dist (x:=w) (y:=v) (s:=A)
  rw [dist_comm w v] at lower
  have boundary : 0.99*ℓ ≤ infDist v A := by linarith only [lower,outward,short]
  refine ⟨mem,⟨boundary,inward⟩,(mem_retainedCubeIndices hd x s lp A k).mpr ⟨?_,?_⟩⟩
  · have h := dist_triangle (bufferedCubeCenter ℓ k) v x
    rw [dist_comm _ v] at h
    change dist v x < 1.5*s at source
    change dist _ x < 1.7*s
    linarith only [h,center,source,radii,lp]
  · have lo := infDist_le_infDist_add_dist (x:=v) (y:=bufferedCubeCenter ℓ k) (s:=A)
    have hi := infDist_le_infDist_add_dist (x:=bufferedCubeCenter ℓ k) (y:=v) (s:=A)
    rw [dist_comm _ v] at hi
    constructor <;> linarith only [lo,hi,center,boundary,inward,lp]

end Capacity.Paper62

