import Paper62.EscapeMarkedTails
import Capacity.MarkedRadialThreshold

/-! A predictable radius for the first excess of newly tested marked volume.
The radius is computed from the observed past and the prospective shells. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical
namespace Capacity.Paper62

private theorem measurable_threshold_radius {S : Type*} [MeasurableSpace S] (L : S → ℝ)
    (mL : Measurable L) (pos : ∀ s, 0≤L s) (g : S → ℝ → ℝ)
    (mg : ∀ r, Measurable fun s => g s r) (cg : ∀ s, Continuous (g s)) (mono : ∀ s, Monotone (g s)) (u : ℝ) :
    ∃ b : S → ℝ, Measurable b ∧ (∀ s, b s<L s → u≤g s (b s)) ∧
      ∀ s l R, 0≤l → l<R → u<g s l → b s<R := by
  let k (q : ℚ) (s : S) := if 0≤(q:ℝ) ∧ u<g s q then (q:ℝ) else L s
  have nonneg (q : ℚ) (s : S) : 0≤k q s := by dsimp only [k]; split_ifs with h; exact h.1; exact pos s
  let b (s : S) := ⨅ q : ℚ, k q s
  have bd (s : S) : BddBelow (range fun q => k q s) := ⟨0,by rintro _ ⟨q,rfl⟩; exact nonneg q s⟩
  have mb : Measurable b := Measurable.iInf fun q => Measurable.ite
    ((MeasurableSet.const (0≤(q:ℝ))).inter (measurableSet_lt measurable_const (mg q))) measurable_const mL
  refine ⟨b,mb,?_,?_⟩
  · intro s lt
    let A := Ici (L s) ∪ (g s ⁻¹' Ici u)
    have closed : IsClosed A := isClosed_Ici.union (isClosed_Ici.preimage (cg s))
    have sub : range (fun q => k q s) ⊆ A := by
      rintro _ ⟨q,rfl⟩
      dsimp only [k]
      split_ifs with h
      · exact Or.inr h.2.le
      · exact Or.inl (mem_Ici.mpr le_rfl)
    have mem : b s∈A := (closure_minimal sub closed) (csInf_mem_closure (range_nonempty _) (bd s))
    exact mem.resolve_left (not_le.mpr lt)
  · intro s l R lp lt crossed
    obtain ⟨q,lo,hi⟩ := exists_rat_btwn lt
    have enough : 0≤(q:ℝ) ∧ u<g s q := ⟨lp.trans lo.le,crossed.trans_le (mono s lo.le)⟩
    exact (ciInf_le (bd s) q).trans_lt (by simpa only [k,if_pos enough] using hi)

namespace ProtectedPolicy
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {D : Set (Space d)}

/-- The left limit of the discovery count is constant during the open part
of a query. The volume includes every marked point tested through radius l. -/
def markedShellExcess (π : ProtectedPolicy d D E) (mark : QueryMark d E) {n : ℕ}
    (s : E × QueryHistory d n) (l : ℝ) :=
  (1-Real.exp (-1))*((markedTotals D mark n s).1+
    volume.real (newlyMarked D mark s ∩ closedBall (π.action n s).1 l))-(markedTotals D mark n s).2

set_option maxHeartbeats 500000 in
theorem marked_shell_threshold (hd : 0<d) (π : ProtectedPolicy d D E) (hD : MeasurableSet D)
    {mark : QueryMark d E} (hm : ∀ n, MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2∈mark n p.1}) (u : ℝ) :
    ∃ b : (n : ℕ) → E × QueryHistory d n → ℝ, (∀ n, Measurable (b n)) ∧
      (∀ n s, b n s<(π.action n s).2 → u≤π.markedShellExcess mark s (b n s)) ∧
      ∀ n s l R, 0≤l → l<R → u<π.markedShellExcess mark s l → b n s<R := by
  have coeff : 0≤1-Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have each (n : ℕ) := by
    apply measurable_threshold_radius (fun s : E × QueryHistory d n => ((π.action n s).2:ℝ))
      (π.measurable_action n).snd.coe_nnreal_real (fun s => (π.action n s).2.coe_nonneg) (π.markedShellExcess mark) _ _ _ u
    · intro r
      have mW := measurableSet_newlyMarked (mark:=mark) hD (hm n)
      have m := mW.inter (measurableSet_le (measurable_snd.dist (((π.measurable_action n).comp measurable_fst).fst)) (measurable_const (a:=r)))
      have mv := (measurable_measure_prodMk_left (ν:=(volume : Measure (Space d))) m).ennreal_toReal
      have mt := measurable_markedTotals hD hm n
      exact (measurable_const.mul (mt.fst.add mv)).sub (measurable_from_top (f:=fun j : ℕ => (j:ℝ)) |>.comp mt.snd)
    · intro s
      have mW : MeasurableSet (newlyMarked D mark s) := by
        change MeasurableSet (Prod.mk s ⁻¹' {p : (E × QueryHistory d n) × Space d | p.2∈newlyMarked D mark p.1})
        exact (measurableSet_newlyMarked (n:=n) (mark:=mark) hD (hm n)).preimage
          (measurable_prodMk_left (x:=s) (β:=Space d))
      have cv : Continuous (fun r : ℝ => volume.real (newlyMarked D mark s ∩ closedBall (π.action n s).1 r)) := by
        simpa only [inter_comm (newlyMarked D mark s),Measure.real,marked_closedBall_volume_eq_ball hd] using
          (continuous_marked_ball_volume_toReal (M:=newlyMarked D mark s) hd (π.action n s).1 mW)
      exact (continuous_const.mul (continuous_const.add cv)).sub continuous_const
    · intro s l r le
      apply sub_le_sub_right
      apply mul_le_mul_of_nonneg_left _ coeff
      apply add_le_add_right
      exact measureReal_mono (inter_subset_inter_right _ (closedBall_subset_closedBall le))
        (isBounded_closedBall.subset inter_subset_right).measure_lt_top.ne
  choose b mb cap crosses using each
  exact ⟨b,mb,cap,crosses⟩

end ProtectedPolicy
end Capacity.Paper62
