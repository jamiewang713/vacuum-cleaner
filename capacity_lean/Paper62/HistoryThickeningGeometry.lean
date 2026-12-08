import Paper62.BallUnionInflation

/-! Closed outer radii and localization of inscribed balls in (4.3). -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

theorem closed_ball_union_inflation {d : ℕ} (S : Set (Space d)) {a R : ℝ}
    (ha : 0 < a) (hR : a ≤ R) :
    volume (⋃ c ∈ S, closedBall c R) ≤ ENNReal.ofReal ((R/a)^d)*volume (⋃ c ∈ S, ball c a) := by
  let V := volume (⋃ c ∈ S, ball c a)
  have hpos := ha.trans_le hR
  have ht : Tendsto (fun u : ℝ => ENNReal.ofReal ((u/a)^d)) (𝓝[>] R) (𝓝 (ENNReal.ofReal ((R/a)^d))) :=
    (Continuous.tendsto (ENNReal.continuous_ofReal.comp (show Continuous (fun u : ℝ => (u/a)^d) by fun_prop)) R).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.Tendsto.mul_const (b := V) ht (Or.inl (by positivity)))
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hru : R < u := hu
  have hp := hpos.trans hru
  have h := ball_union_contraction_set S ha (hR.trans hru.le)
  have eq : ENNReal.ofReal ((u/a)^d)*ENNReal.ofReal ((a/u)^d) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),← mul_pow,show u/a*(a/u)=1 by field_simp,one_pow,ENNReal.ofReal_one]
  have sub := measure_mono (μ := (volume : Measure (Space d))) (iUnion₂_mono (s := fun c (_ : c ∈ S) => closedBall c R)
    fun c _ => (closedBall_subset_ball hru : closedBall c R ⊆ ball c u))
  exact sub.trans (by simpa only [← mul_assoc,eq,one_mul] using mul_le_mul_right h (ENNReal.ofReal ((u/a)^d)))

theorem inscribed_ball_at_point {d : ℕ} (c y : Space d) {a L : ℝ} (ha : 0 < a)
    (hL : a ≤ L) (hy : y ∈ closedBall c L) :
    ∃ b, dist y b ≤ a ∧ ball b a ⊆ closedBall c L := by
  by_cases h : dist y c ≤ a
  · exact ⟨c,h,fun _ hw => (mem_ball.mp hw).le.trans hL⟩
  let t := a / dist y c
  have hp : 0 < dist y c := by linarith
  have ht : 0 ≤ t := div_nonneg ha.le hp.le
  have hone : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  let b := AffineMap.lineMap y c t
  have hprod : t*dist y c = a := div_mul_cancel₀ _ hp.ne'
  have left : dist b y = a := by simpa only [b,dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht] using hprod
  have right : dist b c = (1-t)*dist y c := by simp only [b,dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hone)]
  refine ⟨b,(dist_comm y b).trans_le left.le,fun w hw => ?_⟩
  exact (dist_triangle w b c).trans (by nlinarith [mem_ball.mp hw,mem_closedBall.mp hy])

end Capacity.Paper62
