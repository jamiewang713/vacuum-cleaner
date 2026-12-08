import Paper62.PropositionSixThree
import Paper62.RelaxationMeasurability

/-! Measurability of the central continuum-of-balls event on the original query trace. -/
noncomputable section
open MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal
namespace Capacity.Paper62

/-- For an open ball, a common mass bound at dense centers extends to all centers,
including the boundary of the closed region of allowed centers. -/
private theorem measure_ball_bound_dense {d : ℕ} {D : Set (Space d)} {f : ℕ → D} (dense : DenseRange f)
    (μ : Measure (Space d)) (w : D) (s : ℝ) (c : ℝ≥0∞) (h : ∀ n, μ (ball (f n).val s)≤c) :
    μ (ball w.val s)≤c := by
  let J := {q : ℚ // (q:ℝ)<s}
  let A (i : J) := ball w.val (i.val:ℝ)
  have directed : Directed (· ⊆ ·) A := by
    intro i j
    rcases le_total i.val j.val with ij|ji
    · exact ⟨j,ball_subset_ball (by exact_mod_cast ij),Subset.rfl⟩
    · exact ⟨i,Subset.rfl,ball_subset_ball (by exact_mod_cast ji)⟩
  have union : (⋃ i, A i)=ball w.val s := by
    ext x; constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_ball.mpr ((mem_ball.mp hi).trans i.property)
    · intro hx
      obtain ⟨r,lo,hi⟩ := exists_rat_btwn (mem_ball.mp hx)
      exact mem_iUnion.mpr ⟨⟨r,hi⟩,mem_ball.mpr lo⟩
  rw [← union,directed.measure_iUnion]
  apply iSup_le
  intro i
  obtain ⟨j,hj⟩ := dense.exists_dist_lt w (sub_pos.mpr i.property)
  apply (measure_mono ?_).trans (h j)
  intro x hx
  have near : dist w.val (f j).val<s-(i.val:ℝ) := hj
  change dist x (f j).val<s
  linarith only [dist_triangle x w.val (f j).val,(mem_ball.mp hx : dist x w.val<(i.val:ℝ)),near]

/-- The event bounded by Proposition 6.3 is measurable on the path of protected
observations with its product sigma-algebra. -/
theorem measurableSet_failedLargeBall {d : ℕ} (o : Space d) {R : ℝ} (rp : 0≤R) (r : ℝ) :
    MeasurableSet (failedLargeBall o R r) := by
  let D := closedBall o (1.5*R)
  let : Nonempty D := ⟨⟨o,mem_closedBall_self (by positivity)⟩⟩
  let f := denseSeq D
  let good (j : ℕ) (tr : ℕ → ProtectedQuery d) := ∀ i : ℕ, ∀ s ∈ Icc r R,
    protectedMass (ball o (4*R)) tr j (ball (f i).val s)≤ENNReal.ofReal (s^6)
  have mg (j : ℕ) : MeasurableSet {tr | good j tr} := by
    change MeasurableSet {tr | ∀ i : ℕ, ∀ s ∈ Icc r R, protectedMass (ball o (4*R)) tr j (ball (f i).val s)≤ENNReal.ofReal (s^6)}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_all_relaxed_radii isBounded_ball measurable_id j (measurable_const (a:=(f i).val)) r R
  have eq : failedLargeBall o R r={tr | ∃ j : ℕ, (∀ k<j, protectedCount tr k (ball o R)<⌈R^2*(Real.log R)^3⌉₊) ∧ ¬good j tr} := by
    ext tr
    constructor
    · rintro ⟨j,spend,w,hw,s,hs,fail⟩
      refine ⟨j,spend,fun all => fail.not_ge ?_⟩
      let P := historyMassMeasure (protectedHistory (ball o (4*R)) tr j) tr j
      have id (z : Space d) : P (ball z s)=protectedMass (ball o (4*R)) tr j (ball z s) :=
        historyMassMeasure_apply _ _ _ measurableSet_ball
      rw [← id]
      apply measure_ball_bound_dense (denseRange_denseSeq D) P (⟨w,hw⟩:D)
      intro i; rw [id]; exact all i s hs
    · rintro ⟨j,spend,fail⟩
      change ¬∀ i : ℕ, ∀ s ∈ Icc r R, protectedMass (ball o (4*R)) tr j (ball (f i).val s)≤ENNReal.ofReal (s^6) at fail
      push Not at fail
      obtain ⟨i,s,hs,bad⟩ := fail
      exact ⟨j,spend,(f i).val,(f i).property,s,hs,bad⟩
  rw [eq]
  simp only [ofPred_exists,ofPred_and,ofPred_forall]
  refine MeasurableSet.iUnion fun j => MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_) (mg j).compl
  exact measurableSet_lt (measurable_protectedCount_ball measurable_id k (measurable_const (a:=o)) R) measurable_const

end Capacity.Paper62
