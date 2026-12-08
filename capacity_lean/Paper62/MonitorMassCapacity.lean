import Paper62.UnbufferedCapacityBound
import Paper62.HistoryThickeningBound
import Paper62.MonitorStop

/-! The single-monitor probability estimate used at the first crossing on page 15. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity.Paper62.ProtectedPolicy

/-- Combine the original protected play's capacity and discovery tails at the
same partial query. The last-exit inequality is tested on that realized history. -/
theorem monitor_mass_capacity_tail {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) (π : ProtectedPolicy d (ball o (4*R)) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (x : Space d) (s : ℝ)
    (inside : ball x (s+3*unitVolumeRadius d+3) ⊆ ball o (4*R))
    {m H : ℕ} (hm : m < H/2) (evenH : Even H) (K : ℕ) {u w : ℝ} (hu : 1 ≤ u) (hw : 0 ≤ w) :
    let L := 1+Real.log (2+volume.real (ball x (2*s)))
    let b := 200*m*(1+(K:ℝ)/H+u)*L
    let Q := ball x (s+3*unitVolumeRadius d+3)
    (ν.prod μ) {z | ∃ (n : ℕ) (l : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R) ≤ K ∧
      l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧
      let F := π.partialHistory z.1 (cfg z.2) n l
      volume (F ∩ Q) ≤ ENNReal.ofReal w*unbufferedEscapeCapacity μ cfg (ball o (4*R)) (ball o R) x s F m H ∧
      2*Real.exp (5*Real.sqrt d)*(Real.exp 1*w*b+u+1) < π.partialMonitorMass z.1 (cfg z.2) n l (ball x s)} ≤
      ENNReal.ofReal ((6*L+1)*Real.exp (-u)) := by
  intro L b Q
  have Lp : 0 ≤ L := by
    dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ 2+volume.real (ball x (2*s)) by linarith [measureReal_nonneg (μ := volume) (s := ball x (2*s))])]
  have up : 0 ≤ u := by linarith
  have bp : 0 ≤ b := by dsimp [b]; positivity
  let cap (z : E × Ω) (n : ℕ) (l : ℝ) := unbufferedEscapeCapacity μ cfg (ball o (4*R)) (ball o R) x s (π.partialHistory z.1 (cfg z.2) n l) m H
  let A := {z : E × Ω | ∃ (n : ℕ) (l : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R) ≤ K ∧
    l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧ ENNReal.ofReal b < cap z n l}
  let B := {z : E × Ω | ∃ (n : ℕ) (l : ℝ), l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧
    (Real.exp 1-1)*volume.real (π.partialHistory z.1 (cfg z.2) n l ∩ Q)+u < π.partialCount z.1 (cfg z.2) n l Q}
  have a : (ν.prod μ) A ≤ ENNReal.ofReal (6*L*Real.exp (-u)) :=
    π.unbuffered_capacity_bound hp hc hd o (4*R) ν measurableSet_ball x s hm evenH K hu
  have b' : (ν.prod μ) B ≤ ENNReal.ofReal (Real.exp (-u)) :=
    π.regional_discovery_bound hp hc hd measurableSet_ball isBounded_ball ν measurableSet_ball u
  apply (measure_mono (t := A ∪ B) ?_).trans ((measure_union_le A B).trans ((add_le_add a b').trans_eq ?_))
  · rintro z ⟨n,l,spend,hl,vol,cross⟩
    by_contra! neither
    have hcap : cap z n l ≤ ENNReal.ofReal b := le_of_not_gt fun p => neither (Or.inl ⟨n,l,spend,hl,p⟩)
    let F := π.partialHistory z.1 (cfg z.2) n l
    let count := π.partialCount z.1 (cfg z.2) n l Q
    have hc' : (count:ℝ) ≤ (Real.exp 1-1)*volume.real (F ∩ Q)+u := le_of_not_gt fun p => neither (Or.inr ⟨n,l,hl,p⟩)
    have volumeBound : volume.real (F ∩ Q) ≤ w*b := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hw bp)
      (vol.trans ((mul_le_mul_right hcap _).trans_eq (ENNReal.ofReal_mul hw).symm))
    have fin : volume (F ∩ Q) ≠ ∞ := (isBounded_ball.subset (inter_subset_right (s := F))).measure_lt_top.ne
    have thick := π.history_thickening_bound hd z.1 (cfg z.2) n l x s inside
    let p := (1+1/unitVolumeRadius d)^d
    change volume (cthickening 1 F ∩ ball x s) ≤ ENNReal.ofReal p*(volume (F ∩ Q)+count+1) at thick
    have pp : 0 ≤ p := by dsimp [p]; have := unitVolumeRadius_pos d; positivity
    have tr := ENNReal.toReal_mono (by finiteness) thick
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal pp,ENNReal.toReal_add (by finiteness) (by simp),
      ENNReal.toReal_add fin (by simp),ENNReal.toReal_natCast,ENNReal.toReal_one] at tr
    let G := Real.exp (5*Real.sqrt d)
    have factor : p ≤ G := unit_ball_inflation_cost hd
    have one : 1 ≤ G := Real.one_le_exp (by positivity)
    have countSmall : π.partialCount z.1 (cfg z.2) n l (ball x s) ≤ count := by
      dsimp only [count,partialCount,protectedCount]
      apply Finset.card_le_card
      intro j hj
      obtain ⟨time,y,hy,hyj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨time,y,ball_subset_ball (by linarith [unitVolumeRadius_pos d] : s ≤ s+3*unitVolumeRadius d+3) hy,hyj⟩
    have insideBound : volume.real (F ∩ Q)+count+1 ≤ Real.exp 1*w*b+u+1 := by
      linarith [mul_le_mul_of_nonneg_left volumeBound (Real.exp_pos 1).le]
    have sumPos : 0 ≤ volume.real (F ∩ Q)+count+1 := by positivity
    have thickBound := mul_le_mul factor insideBound sumPos (Real.exp_pos _).le
    have cnt : (count:ℝ) ≤ G*(Real.exp 1*w*b+u+1) := by
      have h := mul_le_mul_of_nonneg_right one (sumPos.trans insideBound)
      linarith [measureReal_nonneg (μ := volume) (s := F ∩ Q)]
    change 2*G*(Real.exp 1*w*b+u+1) < volume.real (cthickening 1 F ∩ ball x s)+_ at cross
    change volume.real (cthickening 1 F ∩ ball x s) ≤ p*(volume.real (F ∩ Q)+count+1) at tr
    linarith only [cross,tr,thickBound,cnt,(Nat.cast_le.mpr countSmall : (π.partialCount z.1 (cfg z.2) n l (ball x s):ℝ) ≤ count)]
  · rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]; congr 1; ring

end Capacity.Paper62.ProtectedPolicy
