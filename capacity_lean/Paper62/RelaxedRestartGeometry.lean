import Paper62.FreeCoreGeometry
import Paper62.HistoryThickeningGeometry

/-! Old search balls near an all-scale relaxed ordinary landing (page 16). -/
noncomputable section
open MeasureTheory Metric Set
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

/-- The mass test at s₀ excludes any old ball of radius at least 1.02 a_d
that reaches within t of the tip, provided the inscribed ball fits in the test. -/
theorem relaxed_nearby_query_radius (hd : 0 < d) (W : Path d) (n : ℕ) (w : Space d)
    {s₀ t : ℝ} (room : t+2*(1.02*unitVolumeRadius d) ≤ s₀) (small : s₀^6 < (1.02:ℝ)^d)
    (relaxed : protectedMass univ (freeQuery W) n (ball w s₀) ≤ ENNReal.ofReal (s₀^6))
    {i : ℕ} (hi : i < n) (meet : (closedBall (W i) (dist (W i) (W (i+1))) ∩ ball w t).Nonempty) :
    dist (W i) (W (i+1)) < 1.02*unitVolumeRadius d ∧ W i ∈ ball w s₀ := by
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  obtain ⟨y,hy,hyw⟩ := meet
  have short : dist (W i) (W (i+1)) < 1.02*a := by
    by_contra! large
    obtain ⟨b,near,inside⟩ := inscribed_ball_at_point (W i) y (show 0 < 1.02*a by positivity) large hy
    have sub : ball b (1.02*a) ⊆ cthickening 1 (protectedHistory univ (freeQuery W) n) ∩ ball w s₀ := by
      intro z hz
      refine ⟨self_subset_cthickening _ ?_,mem_ball.mpr ?_⟩
      · apply mem_iUnion₂.mpr
        refine ⟨i,Finset.mem_range.mpr hi,by simp,?_⟩
        change z ∈ closedBall (W i) (min (dist (W i) (W (i+1))) (dist (W i) (W (i+1))))
        simpa only [min_self] using inside hz
      · have by' := dist_triangle b y w
        rw [dist_comm b y] at by'
        change t+2*(1.02*a) ≤ s₀ at room
        linarith [mem_ball.mp hz,mem_ball.mp hyw,dist_triangle z b w]
    have vol : volume (ball b (1.02*a)) = ENNReal.ofReal ((1.02:ℝ)^d) := by
      rw [Measure.addHaar_ball_mul_of_pos volume b (by norm_num : (0:ℝ)<1.02) a,
        finrank_euclideanSpace_fin,volume_ball_unitVolumeRadius hd,mul_one]
    have bound := ((measure_mono (μ:=volume) sub).trans
      (le_add_right le_rfl : _ ≤ protectedMass univ (freeQuery W) n (ball w s₀))).trans relaxed
    rw [vol] at bound
    exact small.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound)
  refine ⟨short,mem_ball.mpr ?_⟩
  have dist := dist_triangle (W i) y w
  rw [dist_comm (W i) y] at dist
  change t+2*(1.02*a) ≤ s₀ at room
  linarith [mem_closedBall.mp hy,mem_ball.mp hyw]

/-- Each old center except the initial one is an earlier landing. Multiplicities
are retained even for a path that visits a location more than once. -/
theorem relaxed_old_centers (W : Path d) (n : ℕ) (w : Space d) (s₀ : ℝ)
    (relaxed : protectedMass univ (freeQuery W) n (ball w s₀) ≤ ENNReal.ofReal (s₀^6)) :
    (((Finset.range n).filter fun i => W i ∈ ball w s₀).card:ℝ) ≤ 1+s₀^6 := by
  let B := ball w s₀
  let J := (Finset.range n).filter fun i => W (i+1) ∈ B
  have count : protectedCount (freeQuery W) n B = J.card := by simp [protectedCount,freeQuery,J]
  have sub : ((Finset.range n).filter fun i => W i ∈ B) ⊆ insert 0 (J.image (·+1)) := by
    intro i hi
    obtain ⟨hr,hw⟩ := Finset.mem_filter.mp hi
    cases i with
    | zero => exact Finset.mem_insert_self .. 
    | succ k =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (k.lt_succ_self.trans (Finset.mem_range.mp hr)),hw⟩,rfl⟩)
  have card := (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right Finset.card_image_le 1))
  have mass : (J.card:ℝ≥0∞) ≤ ENNReal.ofReal (s₀^6) := by
    rw [← count]
    exact (le_add_left (le_refl _) : _ ≤ protectedMass univ (freeQuery W) n B).trans relaxed
  have bound : (J.card:ℝ) ≤ s₀^6 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    simpa only [ENNReal.ofReal_natCast] using mass
  have c : (((Finset.range n).filter fun i => W i ∈ B).card:ℝ) ≤ J.card+1 := by exact_mod_cast card
  linarith

end Capacity.Paper62
