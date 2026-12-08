import Paper62.ThickeningVolume
import Paper62.RegionalDiscoveryBound
import Paper62.BufferedExposure

/-! Equation (4.3) for a stopped protected history, including stops
inside a query and the contribution of its initial center. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem unit_ball_inflation_cost {d : ℕ} (hd : 0 < d) :
    (1+1/unitVolumeRadius d)^d ≤ Real.exp (5*Real.sqrt d) := by
  let a := unitVolumeRadius d
  have ha : 0 < a := unitVolumeRadius_pos d
  have hl : Real.sqrt (d:ℝ)/5 ≤ a := unitVolumeRadius_ge_sqrt_div_five hd
  have h := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (d:ℝ))
  have he : (d:ℝ)*(1/a) ≤ 5*Real.sqrt d := by
    rw [one_div,← div_eq_mul_inv,div_le_iff₀ ha]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    _ ≤ (Real.exp (1/a))^d := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1/a)]) d
    _ = Real.exp ((d:ℝ)*(1/a)) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr he

namespace ProtectedPolicy

theorem history_thickening_bound {d : ℕ} {E : Type*} [MeasurableSpace E] {D : Set (Space d)}
    (hd : 0 < d) (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (l : ℝ) (x : Space d) (s : ℝ) :
    let a := unitVolumeRadius d
    let Q := ball x (s+3*a+3)
    let F := π.partialHistory e q n l
    Q ⊆ D → volume (cthickening 1 F ∩ ball x s) ≤ ENNReal.ofReal ((1+1/a)^d) *
      (volume (F ∩ Q) + π.partialCount e q n l Q + 1) := by
  intro a Q F inside
  let tr := π.queryTrace e q
  let c (i : ℕ) := (tr i).center
  let L (i : ℕ) := if i = n then l else ((tr i).radius:ℝ)
  let I := Finset.range (n+1)
  have cover (y : Space d) (hy : y ∈ F) : ∃ i ∈ I, y ∈ closedBall (c i) (L i) ∧
      closure D ∩ closedBall (c i) (L i) ⊆ F := by
    rcases hy with prev|cur
    · obtain ⟨i,hi⟩ := mem_iUnion.mp prev
      rw [history_apply_trace] at hi
      have hL : L i = (tr i).radius := if_neg i.isLt.ne
      refine ⟨i,Finset.mem_range.mpr (by have := i.isLt; omega),hL.symm ▸ hi.2,?_⟩
      intro w hw
      apply Or.inl
      refine mem_iUnion.mpr ⟨i,?_⟩
      rw [history_apply_trace]
      rwa [hL] at hw
    · have hL : L n = l := if_pos rfl
      exact ⟨n,Finset.mem_range.mpr n.lt_succ_self,hL.symm ▸ cur.2,hL.symm ▸ subset_union_right⟩
  have bound := local_thickening_volume hd D F (isClosed_prospectiveSweep ..) I c L cover x s inside
  have count := π.centers_le_marked_count e q Q inside (fun _ _ => Q) n (fun _ _ => inter_subset_left)
  rw [regional_marked_count] at count
  have hn : protectedCount tr n Q ≤ π.partialCount e q n l Q := by
    unfold partialCount protectedCount
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.range_mono
    split_ifs <;> omega
  have hcard := count.trans (Nat.add_le_add_left hn 1)
  apply bound.trans
  apply mul_le_mul_right
  rw [add_assoc (volume (F ∩ Q)) _ 1]
  apply add_le_add le_rfl
  exact_mod_cast hcard.trans_eq (Nat.add_comm ..)

/-- Applying the regional discovery exponential in (4.3) leaves a
single exceptional event for every intermediate radius of the play. -/
theorem history_thickening_tail {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) {D : Set (Space d)} (π : ProtectedPolicy d D E) (mD : MeasurableSet D)
    (hb : Bornology.IsBounded D) (ν : Measure E) [IsProbabilityMeasure ν] (x : Space d) (s u : ℝ) :
    let a := unitVolumeRadius d
    let Q := ball x (s+3*a+3)
    Q ⊆ D → (ν.prod μ) {v | ∃ (n : ℕ) (l : ℝ), l ∈ Icc 0 ((π.queryTrace v.1 (cfg v.2) n).radius:ℝ) ∧
      let F := π.partialHistory v.1 (cfg v.2) n l
      (1+1/a)^d*(Real.exp 1*volume.real (F ∩ Q)+u+1) < volume.real (cthickening 1 F ∩ ball x s)} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  intro a Q inside
  apply (measure_mono ?_).trans (π.regional_discovery_bound hp hc hd mD hb ν (Q := Q) measurableSet_ball u)
  rintro v ⟨n,l,hl,h⟩
  refine ⟨n,l,hl,?_⟩
  by_contra! hcount
  let F := π.partialHistory v.1 (cfg v.2) n l
  have fin : volume (F ∩ Q) ≠ ∞ := (isBounded_ball.subset (inter_subset_right (s := F))).measure_lt_top.ne
  have hgeom := π.history_thickening_bound hd v.1 (cfg v.2) n l x s inside
  change _ ≤ ENNReal.ofReal ((1+1/a)^d)*(volume (F ∩ Q)+π.partialCount v.1 (cfg v.2) n l Q+1) at hgeom
  have hreal := ENNReal.toReal_mono (by finiteness) hgeom
  have ha : 0 < a := unitVolumeRadius_pos d
  change volume.real (cthickening 1 F ∩ ball x s) ≤
    (ENNReal.ofReal ((1+1/a)^d)*(volume (F ∩ Q)+π.partialCount v.1 (cfg v.2) n l Q+1)).toReal at hreal
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_add (by finiteness) (by simp),
    ENNReal.toReal_add fin (by simp),ENNReal.toReal_natCast,ENNReal.toReal_one] at hreal
  apply h.not_ge (hreal.trans _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change volume.real (F ∩ Q)+_+1 ≤ Real.exp 1*volume.real (F ∩ Q)+u+1
  change _ ≤ (Real.exp 1-1)*volume.real (F ∩ Q)+u at hcount
  linarith

end ProtectedPolicy
end Capacity.Paper62
