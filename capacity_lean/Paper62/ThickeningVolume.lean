import Paper62.HistoryThickeningGeometry
import Capacity.SparseSetAvoidance928

/-! Localized volume of the thickening of a union of clipped queries. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62
variable {d : ℕ}

theorem local_thickening_volume (hd : 0 < d) (D F : Set (Space d)) (closed : IsClosed F)
    (I : Finset ℕ) (c : ℕ → Space d) (L : ℕ → ℝ)
    (cover : ∀ y ∈ F, ∃ i ∈ I, y ∈ closedBall (c i) (L i) ∧ closure D ∩ closedBall (c i) (L i) ⊆ F)
    (x : Space d) (s : ℝ) :
    let a := unitVolumeRadius d
    let Q := ball x (s+3*a+3)
    Q ⊆ D → volume (cthickening 1 F ∩ ball x s) ≤ ENNReal.ofReal ((1+1/a)^d) *
      (volume (F ∩ Q) + ((I.filter (fun i => c i ∈ Q)).card : ℝ≥0∞)) := by
  intro a Q inside
  have ha : 0 < a := unitVolumeRadius_pos d
  let J := I.filter (fun i => c i ∈ Q)
  let S := {b : Space d | ball b a ⊆ F ∩ Q} ∪ c '' (J : Set ℕ)
  have outer : cthickening 1 F ∩ ball x s ⊆ ⋃ b ∈ S, closedBall b (a+1) := by
    rintro w ⟨near,hw⟩
    rw [closed.cthickening_eq_biUnion_closedBall (by norm_num : (0:ℝ) ≤ 1)] at near
    obtain ⟨y,hy,hwy⟩ := mem_iUnion₂.mp near
    obtain ⟨i,hi,hyc,inc⟩ := cover y hy
    have distwy := mem_closedBall.mp hwy
    have distwx := mem_ball.mp hw
    by_cases big : a ≤ L i
    · obtain ⟨b,hyb,hball⟩ := inscribed_ball_at_point (c i) y ha big hyc
      have hwb := (dist_triangle w y b).trans (add_le_add distwy hyb)
      have localBall : ball b a ⊆ Q := by
        intro z hz
        have h := dist_triangle z b w
        rw [dist_comm b w] at h
        exact (dist_triangle z w x).trans_lt (by linarith [mem_ball.mp hz])
      exact mem_iUnion₂.mpr ⟨b,Or.inl (fun z hz => ⟨inc ⟨subset_closure (inside (localBall hz)),hball hz⟩,localBall hz⟩),
        mem_closedBall.mpr (by linarith)⟩
    · have h := (dist_triangle w y (c i)).trans (add_le_add distwy (mem_closedBall.mp hyc))
      have hc : c i ∈ Q := by
        have hh := dist_triangle (c i) w x
        rw [dist_comm (c i) w] at hh
        change dist (c i) x < s+3*a+3
        linarith
      exact mem_iUnion₂.mpr ⟨c i,Or.inr ⟨i,Finset.mem_filter.mpr ⟨hi,hc⟩,rfl⟩,mem_closedBall.mpr (by linarith)⟩
  have inner : (⋃ b ∈ S, ball b a) ⊆ (F ∩ Q) ∪ ⋃ i ∈ J, ball (c i) a := by
    intro z hz
    obtain ⟨b,hb,hz⟩ := mem_iUnion₂.mp hz
    rcases hb with h|⟨i,hi,rfl⟩
    · exact Or.inl (h hz)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hz⟩)
  have hcnt : volume (⋃ i ∈ J, ball (c i) a) ≤ J.card := by
    apply (measure_biUnion_finset_le ..).trans_eq
    simp only [a,volume_ball_unitVolumeRadius hd,Finset.sum_const, nsmul_one]
  have h := (measure_mono outer).trans (closed_ball_union_inflation S ha (by linarith))
  rw [show (a+1)/a = 1+1/a by rw [add_div,div_self ha.ne']] at h
  exact h.trans (mul_le_mul_right (((measure_mono inner).trans (measure_union_le ..)).trans
    (add_le_add le_rfl hcnt)) _)

end Capacity.Paper62
