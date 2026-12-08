import Paper62.RelaxedRestartGeometry
import Paper62.SparseOverlap

/-! Short searches from outside a frozen relaxed ordinary history on page 16. -/
noncomputable section
open MeasureTheory Metric Set
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem relaxed_capped_overlap {d : ℕ} (hd : 0 < d) (W : Path d) (n : ℕ) (w x : Space d)
    {s₀ t : ℝ} (room : t+2*(1.02*unitVolumeRadius d) ≤ s₀) (small : s₀^6 < (1.02:ℝ)^d)
    (relaxed : protectedMass univ (freeQuery W) n (ball w s₀) ≤ ENNReal.ofReal (s₀^6))
    (out : x ∉ openSearchHistory W n) :
    volume (ball x (1.05*unitVolumeRadius d) ∩ (openSearchHistory W n ∩ ball w t)) ≤
      ENNReal.ofReal ((1+s₀^6)*(1.05*Real.sqrt 3/2)^d) := by
  let r := 1.05*unitVolumeRadius d
  let R (i : ℕ) := dist (W i) (W (i+1))
  let J := ((Finset.range n).filter (fun i => W i ∈ ball w s₀)).filter (fun i => R i ≤ r)
  let lens (i : ℕ) := ball x r ∩ closedBall (W i) (R i)
  have sub : ball x r ∩ (openSearchHistory W n ∩ ball w t) ⊆ ⋃ i ∈ J, lens i := by
    rintro y ⟨hy,hit,loc⟩
    rw [openSearchHistory_eq_union] at hit
    obtain ⟨i,rng,hi⟩ := mem_iUnion₂.mp hit
    obtain ⟨rad,center⟩ := relaxed_nearby_query_radius hd W n w room small relaxed
      (Finset.mem_range.mp rng) ⟨y,ball_subset_closedBall hi,loc⟩
    have cap : R i ≤ r := by dsimp [R,r]; linarith [unitVolumeRadius_pos d]
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨rng,center⟩,cap⟩,hy,ball_subset_closedBall hi⟩
  have vr : volume (ball (0 : Space d) r) = ENNReal.ofReal (1.05^d) := by
    rw [show r = 1.05*unitVolumeRadius d from rfl,Measure.addHaar_ball_mul_of_pos volume _ (by norm_num : (0:ℝ)<1.05),
      finrank_euclideanSpace_fin,volume_ball_unitVolumeRadius hd,mul_one]
  have each (i) (hi : i ∈ J) : volume (lens i) ≤ ENNReal.ofReal ((1.05*Real.sqrt 3/2)^d) := by
    obtain ⟨old,cap⟩ := Finset.mem_filter.mp hi
    have sep : R i ≤ dist x (W i) := by
      by_contra! enter
      apply out
      rw [openSearchHistory_eq_union]
      exact mem_iUnion₂.mpr ⟨i,(Finset.mem_filter.mp old).1,enter⟩
    have bound := exterior_ball_overlap_volume x (W i) (mul_pos (by norm_num : (0:ℝ)<1.05) (unitVolumeRadius_pos d))
      dist_nonneg cap sep
    rw [vr,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),← mul_pow] at bound
    convert bound using 1
    congr 2
    ring
  have size : (J.card:ℝ) ≤ 1+s₀^6 := (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))).trans
    (relaxed_old_centers W n w s₀ relaxed)
  have sum := (measure_mono (μ:=volume) sub).trans ((measure_biUnion_finset_le J lens).trans (Finset.sum_le_sum each))
  apply sum.trans
  simpa only [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) J.card),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right size (show 0 ≤ (1.05*Real.sqrt 3/2)^d by positivity))

end Capacity.Paper62
