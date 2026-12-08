import Paper62.RelaxedNearOverlap
import Paper62.SparseHit

/-! First entrance into the frozen open history before the short-run cutoff. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

theorem capped_early_hit_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (F : Set (Space d)) (mF : MeasurableSet F) (w : Space d) (out : w∉F) (m : ℕ) {s₀ : ℝ}
    (overlap : ∀ x∉F, volume (ball x (1.05*unitVolumeRadius d) ∩
      (F ∩ ball w (((m:ℝ)+1)*(1.05*unitVolumeRadius d))))≤ENNReal.ofReal ((1+s₀^6)*(1.05*Real.sqrt 3/2)^d))
    (short : (m:ℝ)*(Real.sqrt 3/2)^d ≤ 1/2) :
    poissonGreedyLaw μ cfg w {Y | ∃ j < m, Y (j+1) ∈ F} ≤
      (m:ℝ≥0∞)*ENNReal.ofReal ((1+s₀^6)*(1.05*Real.sqrt 3/2)^d) +
      (m:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(1.05:ℝ)^d/2)) := by
  let r := 1.05*unitVolumeRadius d
  have rp : 0 < r := mul_pos (by norm_num) (unitVolumeRadius_pos d)
  let t := ((m:ℝ)+1)*r
  let V (z : Ω) := greedyPath (cfg z).1 w
  let E (j : ℕ) := {z : Ω | V z j ∉ F ∧ V z (j+1) ∈ F ∩ ball w t ∧ dist (V z (j+1)) (V z j) ≤ r}
  have sub : {z : Ω | ∃ j < m, V z (j+1) ∈ F} ⊆ (⋃ i ∈ Finset.range m, E i) ∪ V ⁻¹' finiteJumpEvent m r := by
    rintro z ⟨j,hj,hit⟩
    by_cases long : V z ∈ finiteJumpEvent m r
    · exact Or.inr long
    have cap : V z ∈ cappedPath m r := fun i hi => (lt_of_not_ge fun h => long ⟨i,hi,h⟩).le
    have ex : ∃ i, V z (i+1) ∈ F := ⟨j,hit⟩
    let i := Nat.find ex
    have im : i < m := (Nat.find_min' ex hit).trans_lt hj
    have prev : V z i ∉ F := by
      cases eq : i with
      | zero => exact out
      | succ k => exact Nat.find_min ex (show k < i by omega)
    have disp := cappedPath_displacement (v:=V z) (start:=w) rfl cap (i+1) (by omega)
    have loc : V z (i+1) ∈ ball w t := by
      rw [mem_ball,dist_eq_norm]
      apply disp.trans_lt (mul_lt_mul_of_pos_right ?_ rp)
      exact_mod_cast (show i+1 < m+1 by omega)
    exact Or.inl (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr im,prev,⟨Nat.find_spec ex,loc⟩,
      (dist_comm ..).trans_le (cap i im)⟩)
  have each (j : ℕ) : μ (E j) ≤ ENNReal.ofReal ((1+s₀^6)*(1.05*Real.sqrt 3/2)^d) :=
    capped_entrance_of_overlap hp hd w j mF (mF.inter measurableSet_ball) r _
      overlap
  have big := hp.first_large_jump_tail hd w m rp short
  rw [poissonGreedyLaw,Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable w) (measurableSet_finiteJumpEvent ..),
    show r = 1.05*unitVolumeRadius d from rfl,Measure.addHaar_ball_mul_of_pos volume _ (by norm_num : (0:ℝ)<1.05),
    finrank_euclideanSpace_fin,volume_ball_unitVolumeRadius hd,mul_one,ENNReal.toReal_ofReal (by positivity)] at big
  have me : MeasurableSet {Y : Path d | ∃ j < m, Y (j+1) ∈ F} := by
    simp only [ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (mF.preimage (measurable_pi_apply (j+1)))
  rw [poissonGreedyLaw,Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable w) me]
  apply (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add ?_ big))
  exact (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum (fun j _ => each j)).trans_eq (by simp [nsmul_eq_mul]))

theorem relaxed_early_hit_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d)
    (W : Path d) (n : ℕ) (w : Space d) (out : w ∉ openSearchHistory W n) (m : ℕ) {s₀ : ℝ}
    (room : ((m:ℝ)+1)*(1.05*unitVolumeRadius d)+2*(1.02*unitVolumeRadius d) ≤ s₀)
    (small : s₀^6 < (1.02:ℝ)^d)
    (relaxed : protectedMass univ (freeQuery W) n (ball w s₀) ≤ ENNReal.ofReal (s₀^6))
    (short : (m:ℝ)*(Real.sqrt 3/2)^d ≤ 1/2) :
    poissonGreedyLaw μ cfg w {Y | ∃ j < m, Y (j+1) ∈ openSearchHistory W n} ≤
      (m:ℝ≥0∞)*ENNReal.ofReal ((1+s₀^6)*(1.05*Real.sqrt 3/2)^d) +
      (m:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(1.05:ℝ)^d/2)) := by
  exact capped_early_hit_bound hp hd _ ((measurableSet_openSearchHistory n).preimage (measurable_const.prodMk measurable_id))
    w out m (fun x hx => relaxed_capped_overlap hd W n w x room small relaxed hx) short

end Capacity.Paper62
