import Paper62.BufferedGridGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The equal-radius ball inflation estimate used in (4.3). Adding one
center at a time partitions the union by first covering ball. Radial
contraction of the newly added part stays outside every old smaller ball. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem ball_union_contraction {d : ℕ} (S : Finset (Space d)) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) :
    ENNReal.ofReal ((r/R)^d) * volume (⋃ c ∈ S, ball c R) ≤ volume (⋃ c ∈ S, ball c r) := by
  have hp := hr.trans_le hR
  let a := r/R
  have ha : 0 < a := div_pos hr hp
  have ha' : a ≤ 1 := (div_le_one hp).mpr hR
  have prod : a*R = r := div_mul_cancel₀ _ hp.ne'
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c S hc ih =>
    let U := ⋃ b ∈ S, ball b R
    let V := ⋃ b ∈ S, ball b r
    have mV : MeasurableSet V := S.measurableSet_biUnion fun _ _ => measurableSet_ball
    have inc : AffineMap.homothety c a '' (ball c R \ U) ⊆ ball c r \ V := by
      rintro _ ⟨y,⟨hy,hout⟩,rfl⟩
      let z := AffineMap.homothety c a y
      have hdist : dist c y < R := (dist_comm c y).trans_lt hy
      have hz : dist z c = a*dist c y := by simp [z,Real.norm_eq_abs,ha.le]
      have move : dist y z ≤ R-r := by
        have eq : dist y z = (1-a)*dist c y := by simp [z,Real.norm_eq_abs,sub_nonneg.mpr ha']
        rw [eq]
        nlinarith [mul_le_mul_of_nonneg_left hdist.le (sub_nonneg.mpr ha')]
      refine ⟨hz.trans_lt ((mul_lt_mul_of_pos_left hdist ha).trans_eq prod),?_⟩
      intro hv
      obtain ⟨b,hb,hm⟩ := mem_iUnion₂.mp hv
      exact hout (mem_iUnion₂.mpr ⟨b,hb,(dist_triangle y z b).trans_lt (by linarith [mem_ball.mp hm])⟩)
    have charge := measure_mono (μ := volume) inc
    rw [Measure.addHaar_image_homothety] at charge
    have dim : Module.finrank ℝ (Space d) = d := by simp [Space]
    rw [dim,abs_of_nonneg (pow_nonneg ha.le _)] at charge
    simp only [Finset.set_biUnion_insert]
    change ENNReal.ofReal (a^d)*volume (ball c R ∪ U) ≤ volume (ball c r ∪ V)
    rw [← sdiff_union_self (s := ball c R) (t := U),← sdiff_union_self (s := ball c r) (t := V)]
    apply (mul_le_mul_right (measure_union_le _ _) _).trans
    rw [mul_add,measure_union disjoint_sdiff_left mV]
    exact add_le_add charge ih

/-- The inflation comparison for any set of centers, by finite
subcovers of compact subsets of the larger open union. -/
theorem ball_union_contraction_set {d : ℕ} (S : Set (Space d)) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) :
    ENNReal.ofReal ((r/R)^d) * volume (⋃ c ∈ S, ball c R) ≤ volume (⋃ c ∈ S, ball c r) := by
  have ho : IsOpen (⋃ c ∈ S, ball c R) := isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_ball
  rw [ho.measure_eq_iSup_isCompact volume]
  simp only [ENNReal.mul_iSup, iSup_le_iff]
  intro K sub compact
  obtain ⟨F,hF,fin,cover⟩ := compact.elim_finite_subcover_image (fun _ _ => isOpen_ball) sub
  have h := ball_union_contraction fin.toFinset hr hR
  simp only [Set.Finite.mem_toFinset] at h
  exact ((mul_le_mul_right (measure_mono cover) _).trans h).trans
    (measure_mono (iUnion₂_mono' fun i hi => ⟨i,hF hi,Subset.rfl⟩))

end Capacity.Paper62
