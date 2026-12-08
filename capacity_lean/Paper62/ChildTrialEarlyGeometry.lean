import Paper62.ChildCoreVisits
import Paper62.RelaxedNearOverlap

/-! Local geometry for the early restart at a protected landing. The count
includes the initial center and the inspected volume is clipped to the domain. -/
noncomputable section
open MeasureTheory Metric Set
open scoped Classical ENNReal
namespace Capacity.Paper62
variable {d : ℕ}

def openQueryBalls (tr : ℕ → ProtectedQuery d) (n : ℕ) : Set (Space d) :=
  ⋃ i∈Finset.range n, ball (tr i).center (tr i).radius

theorem ProtectedPolicy.trial_old_centers {D : Set (Space d)} {E : Type*} [MeasurableSpace E]
    (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ) (w : Space d) {s : ℝ}
    (inside : ball w s⊆D)
    (relaxed : protectedMass D (π.queryTrace e q) n (ball w s)≤ENNReal.ofReal (s^6)) :
    (((Finset.range n).filter fun i => (π.queryTrace e q i).center∈ball w s).card:ℝ)≤1+s^6 := by
  let tr := π.queryTrace e q
  let J := (Finset.range n).filter fun i => ∃ z∈ball w s, (tr i).discovery=some z
  have sub : ((Finset.range n).filter fun i => (tr i).center∈ball w s)⊆insert 0 (J.image (·+1)) := by
    intro i hi
    obtain ⟨hr,hw⟩ := Finset.mem_filter.mp hi
    cases i with
    | zero => exact Finset.mem_insert_self ..
    | succ k =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (k.lt_succ_self.trans (Finset.mem_range.mp hr)),_,hw,
          π.hit_of_next_center_mem e q k (inside hw)⟩,rfl⟩)
  have card := (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1))
  have hcard : (((Finset.range n).filter fun i => (tr i).center∈ball w s).card:ℝ)≤J.card+1 := by exact_mod_cast card
  have mass : (J.card:ℝ≥0∞)≤ENNReal.ofReal (s^6) :=
    (le_add_left le_rfl : (protectedCount tr n (ball w s):ℝ≥0∞)≤protectedMass D tr n (ball w s)).trans relaxed
  have count : (J.card:ℝ)≤s^6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa only [ENNReal.ofReal_natCast] using mass)
  linarith only [hcard,count]

theorem trial_nearby_query_radius {D : Set (Space d)} (hd : 0<d) (tr : ℕ → ProtectedQuery d)
    (n : ℕ) (w : Space d) {s₀ t : ℝ} (room : t+2*(1.02*unitVolumeRadius d)≤s₀)
    (inside : ball w s₀⊆D) (small : s₀^6<(1.02:ℝ)^d)
    (relaxed : protectedMass D tr n (ball w s₀)≤ENNReal.ofReal (s₀^6))
    {i : ℕ} (hi : i<n) (meet : (closedBall (tr i).center (tr i).radius ∩ ball w t).Nonempty) :
    ((tr i).radius:ℝ)<1.02*unitVolumeRadius d ∧ (tr i).center∈ball w s₀ := by
  let a := unitVolumeRadius d
  have ap : 0<a := unitVolumeRadius_pos d
  obtain ⟨y,hy,hyw⟩ := meet
  have short : ((tr i).radius:ℝ)<1.02*a := by
    by_contra! large
    obtain ⟨z,near,ins⟩ := inscribed_ball_at_point (tr i).center y (show 0<1.02*a by positivity) large hy
    have localBall : ball z (1.02*a)⊆ball w s₀ := by
      intro v hv
      have zy := dist_triangle z y w
      rw [dist_comm z y] at zy
      change t+2*(1.02*a)≤s₀ at room
      apply mem_ball.mpr; linarith only [dist_triangle v z w,zy,near,mem_ball.mp hv,mem_ball.mp hyw,room]
    have sub : ball z (1.02*a)⊆cthickening 1 (protectedHistory D tr n) ∩ ball w s₀ := by
      intro v hv
      refine ⟨self_subset_cthickening _ (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,subset_closure (inside (localBall hv)),?_⟩),localBall hv⟩
      simpa only [min_self] using ins hv
    have vol : volume (ball z (1.02*a))=ENNReal.ofReal ((1.02:ℝ)^d) := by
      rw [Measure.addHaar_ball_mul_of_pos volume z (by norm_num : (0:ℝ)<1.02) a,finrank_euclideanSpace_fin,volume_ball_unitVolumeRadius hd,mul_one]
    have bound := ((measure_mono (μ:=volume) sub).trans (le_add_right le_rfl : _≤protectedMass D tr n (ball w s₀))).trans relaxed
    rw [vol] at bound
    exact small.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound)
  refine ⟨short,mem_ball.mpr ?_⟩
  have dist := dist_triangle (tr i).center y w
  rw [dist_comm (tr i).center y] at dist
  change t+2*(1.02*a)≤s₀ at room
  linarith only [dist,mem_closedBall.mp hy,mem_ball.mp hyw,room,short,ap]

theorem ProtectedPolicy.trial_capped_overlap {D : Set (Space d)} {E : Type*} [MeasurableSpace E]
    (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (hd : 0<d) (n : ℕ) (w x : Space d)
    {s₀ t : ℝ} (room : t+2*(1.02*unitVolumeRadius d)≤s₀) (inside : ball w s₀⊆D)
    (small : s₀^6<(1.02:ℝ)^d) (relaxed : protectedMass D (π.queryTrace e q) n (ball w s₀)≤ENNReal.ofReal (s₀^6))
    (out : x∉openQueryBalls (π.queryTrace e q) n) :
    volume (ball x (1.05*unitVolumeRadius d) ∩ (openQueryBalls (π.queryTrace e q) n ∩ ball w t))≤
      ENNReal.ofReal ((1+s₀^6)*(1.05*Real.sqrt 3/2)^d) := by
  let tr := π.queryTrace e q
  let r := 1.05*unitVolumeRadius d
  let J := (Finset.range n).filter (fun i => (tr i).center∈ball w s₀)
  let F (i : ℕ) : Set (Space d) := if ((tr i).radius:ℝ)≤r then ball x r ∩ closedBall (tr i).center (tr i).radius else ∅
  have sub : ball x r ∩ (openQueryBalls tr n ∩ ball w t)⊆⋃ i∈J,F i := by
    rintro z ⟨hz,hit,zw⟩
    obtain ⟨i,hi,zi⟩ := mem_iUnion₂.mp hit
    obtain ⟨short,center⟩ := trial_nearby_query_radius hd tr n w room inside small relaxed (Finset.mem_range.mp hi) ⟨z,ball_subset_closedBall zi,zw⟩
    have rad : ((tr i).radius:ℝ)≤r := by dsimp only [r]; linarith only [short,unitVolumeRadius_pos d]
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,center⟩,by simpa only [F,if_pos rad,mem_inter_iff] using And.intro hz (ball_subset_closedBall zi)⟩
  have vr : volume (ball (0 : Space d) r)=ENNReal.ofReal (1.05^d) := by
    rw [show r=1.05*unitVolumeRadius d from rfl,Measure.addHaar_ball_mul_of_pos volume _ (by norm_num : (0:ℝ)<1.05),
      finrank_euclideanSpace_fin,volume_ball_unitVolumeRadius hd,mul_one]
  have each (i) (hi : i∈J) : volume (F i)≤ENNReal.ofReal ((1.05*Real.sqrt 3/2)^d) := by
    by_cases rad : ((tr i).radius:ℝ)≤r
    · have sep : ((tr i).radius:ℝ)≤dist x (tr i).center :=
        le_of_not_gt fun h => out (mem_iUnion₂.mpr ⟨i,(Finset.mem_filter.mp hi).1,h⟩)
      simp only [F,if_pos rad]
      have bound := exterior_ball_overlap_volume x (tr i).center (mul_pos (by norm_num : (0:ℝ)<1.05) (unitVolumeRadius_pos d))
        (tr i).radius.coe_nonneg rad sep
      rw [vr,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),← mul_pow] at bound
      convert bound using 1; congr 2; ring
    · simp [F,rad]
  have sum := (measure_mono (μ:=volume) sub).trans ((measure_biUnion_finset_le J F).trans (Finset.sum_le_sum each))
  have size : (J.card:ℝ)≤1+s₀^6 := π.trial_old_centers e q n w inside relaxed
  apply sum.trans
  simpa only [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) J.card),ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right size (show 0≤(1.05*Real.sqrt 3/2)^d by positivity))

end Capacity.Paper62

