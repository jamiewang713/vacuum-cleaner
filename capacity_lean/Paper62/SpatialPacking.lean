import Paper62.ThickeningVolume

/-! Packing and finite open-ball covers for the monitored regions of (4.4). -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity.Paper62
variable {d : ℕ}

private theorem cover_of_packing_bound (A : Set (Space d)) {r M : ℝ} (hr : 0 < r)
    (bound : ∀ S : Finset (Space d), (S : Set (Space d)) ⊆ A →
      (S : Set (Space d)).Pairwise (fun x y => r ≤ dist x y) → (S.card:ℝ) ≤ M) :
    ∃ S : Finset (Space d), (S : Set (Space d)) ⊆ A ∧ A ⊆ ⋃ x ∈ S, ball x r ∧ (S.card:ℝ) ≤ M := by
  let good (S : Finset (Space d)) := (S : Set (Space d)) ⊆ A ∧ (S : Set (Space d)).Pairwise (fun x y => r ≤ dist x y)
  let J := (Finset.range (⌈M⌉₊+1)).filter fun j => ∃ S : Finset (Space d), good S ∧ S.card = j
  have hJ : J.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),∅,by simp [good],rfl⟩⟩
  obtain ⟨S,hS,card⟩ := (Finset.mem_filter.mp (J.max'_mem hJ)).2
  refine ⟨S,hS.1,?_,bound S hS.1 hS.2⟩
  intro y hy
  by_contra outside
  have sep (x) (hx : x ∈ S) : r ≤ dist y x := le_of_not_gt fun h => outside (mem_iUnion₂.mpr ⟨x,hx,h⟩)
  have new : y ∉ S := fun h => by have := sep y h; simp at this; linarith
  let S' := insert y S
  have hg : good S' := by
    simp only [good,S',Finset.coe_insert]
    exact ⟨insert_subset hy hS.1, hS.2.insert (fun x hx _ => ⟨sep x hx,dist_comm y x ▸ sep x hx⟩)⟩
  have hi : S'.card ≤ ⌈M⌉₊ := by exact_mod_cast (bound S' hg.1 hg.2).trans (Nat.le_ceil M)
  have contra := Finset.le_max' J S'.card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),S',hg,rfl⟩)
  simp only [S',Finset.card_insert_of_notMem new,card] at contra
  omega

private theorem disjoint_packing_volume (S : Finset (Space d)) {r : ℝ}
    (sep : (S : Set (Space d)).Pairwise (fun x y => 2*r ≤ dist x y)) :
    volume.real (⋃ x ∈ S, ball x r) = (S.card:ℝ)*volume.real (ball (0 : Space d) r) := by
  have disj : (S : Set (Space d)).PairwiseDisjoint (fun x => ball x r) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro w hw hw'
    have h := dist_triangle x w y
    rw [dist_comm x w] at h
    linarith [sep hx hy ne,mem_ball.mp hw,mem_ball.mp hw']
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)]
  simp only [Measure.real,Measure.addHaar_ball_center volume,Finset.sum_const,nsmul_eq_mul]

/-- A local bound on unit-thickened volume controls the number of open
unit balls needed to cover the tested points with half-unit margin. -/
theorem unit_cover_of_thickened_volume (hd : 0 < d) (F A W : Set (Space d)) (hA : A ⊆ F)
    (margin : ∀ x ∈ A, ball x (1/2) ⊆ W) (bounded : Bornology.IsBounded W) :
    ∃ S : Finset (Space d), (S : Set (Space d)) ⊆ A ∧ A ⊆ ⋃ x ∈ S, ball x 1 ∧
      (S.card:ℝ) ≤ (Real.sqrt d)^d * volume.real (cthickening 1 F ∩ W) := by
  apply cover_of_packing_bound A (by norm_num)
  intro S sub sep
  have packed := disjoint_packing_volume S (r := 1/2) (by norm_num; exact sep)
  have contain : (⋃ x ∈ S, ball x (1/2)) ⊆ cthickening 1 F ∩ W := by
    intro w hw
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hw
    exact ⟨mem_cthickening_of_dist_le w x 1 F (hA (sub hx)) (by linarith [mem_ball.mp h]),margin x (sub hx) h⟩
  have mass := measureReal_mono (μ := volume) contain (bounded.subset inter_subset_right).measure_lt_top.ne
  have hvol := unitVolumeRadius_pos d
  rw [packed,Measure.real,volume_ball_from_normalized hvol (volume_ball_unitVolumeRadius hd 0)
    (by norm_num : (0:ℝ)<1/2),ENNReal.toReal_ofReal (pow_nonneg (div_nonneg (by norm_num) hvol.le) d)] at mass
  have hr := normalized_ball_radius_upper hd (unitVolumeRadius_pos d) (volume_ball_unitVolumeRadius hd 0)
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  have cancel : (2*a)^d*((1/2)/a)^d = 1 := by rw [← mul_pow,show 2*a*((1/2)/a)=1 by field_simp]; simp
  have h := mul_le_mul_of_nonneg_left mass (pow_nonneg (show 0 ≤ 2*a by positivity) d)
  calc
    _ = (2*a)^d * ((S.card:ℝ)*(((1/2)/a)^d)) := by rw [mul_left_comm,cancel,mul_one]
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by dsimp [a]; linarith) _) measureReal_nonneg

/-- A net with centers in the given subset, using the volume budget of its enclosing ball. -/
theorem subset_ball_packing_cover (hd : 0 < d) (o : Space d) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    {A : Set (Space d)} (subA : A ⊆ closedBall o R) :
    ∃ S : Finset (Space d), (S : Set (Space d)) ⊆ A ∧ A ⊆ ⋃ x ∈ S, ball x r ∧
      (S.card:ℝ) ≤ (1+2*R/r)^d := by
  apply cover_of_packing_bound _ hr
  intro S sub sep
  have hh : 0 < r/2 := by positivity
  have disj := disjoint_packing_volume S (r := r/2) (by simpa only [show 2*(r/2)=r by ring] using sep)
  have inc : (⋃ x ∈ S, ball x (r/2)) ⊆ ball o (R+r/2) := by
    intro y hy
    obtain ⟨x,hx,hw⟩ := mem_iUnion₂.mp hy
    exact (dist_triangle y x o).trans_lt (by linarith [mem_ball.mp hw,mem_closedBall.mp (subA (sub hx))])
  have h := measureReal_mono (μ := volume) inc measure_ball_lt_top.ne
  rw [disj] at h
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  have vol (z : Space d) {ρ : ℝ} (hρ : 0 < ρ) : volume.real (ball z ρ) = (ρ/a)^d := by
    rw [Measure.real,Measure.addHaar_ball_center volume,volume_ball_from_normalized ha (volume_ball_unitVolumeRadius hd 0) hρ,
      ENNReal.toReal_ofReal (by positivity)]
  rw [vol _ hh,vol _ (add_pos_of_nonneg_of_pos hR hh)] at h
  apply (mul_le_mul_iff_left₀ (pow_pos (div_pos hh ha) d)).mp
  rw [← mul_pow,show (1+2*R/r)*(r/2/a) = (R+r/2)/a by field_simp; ring]
  exact h

/-- A scale-r net for a closed ball, with centers still in that ball. -/
theorem closed_ball_packing_cover (hd : 0 < d) (o : Space d) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ S : Finset (Space d), (S : Set (Space d)) ⊆ closedBall o R ∧ closedBall o R ⊆ ⋃ x ∈ S, ball x r ∧
      (S.card:ℝ) ≤ (1+2*R/r)^d := subset_ball_packing_cover hd o hR hr Subset.rfl

end Capacity.Paper62
