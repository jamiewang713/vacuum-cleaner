import Paper62.BufferedCapacityBound
import Paper62.MonitorStop
import Paper62.RegionalDiscoveryBound

/-! A buffered monitor and its discovery compensator at a common partial query. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity.Paper62.ProtectedPolicy

/-- The estimate is simultaneous in the partial query time and radius. A lower
capacity bound for its realized history controls its entire monitored mass. -/
theorem buffered_monitor_mass_tail {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0<d) (o : Space d) (R : ℝ) (π : ProtectedPolicy d (ball o (4*R)) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (x : Space d) {s : ℝ} (ss : 20≤s)
    (inside : ball x (2*s+10) ⊆ ball o (4*R)) {m H : ℕ} (mp : 0<m) (mh : m<H/2)
    (even : Even H) (K : ℕ) {u w : ℝ} (up : 1≤u) (wp : 0≤w) :
    let L := Real.log (2*s)
    let b := Real.exp (20*d*Real.log (2*d))*m*(1+(K:ℝ)/H+u)*L
    let Q := ball x s
    (ν.prod μ) {z | ∃ (n : ℕ) (l : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R)≤K ∧
      l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧
      let F := π.partialHistory z.1 (cfg z.2) n l
      volume (cthickening 1 F ∩ Q) ≤ ENNReal.ofReal w*bufferedEscapeCapacity μ cfg (ball o (4*R)) (ball o R) x s F m H ∧
      Real.exp 1*w*b+u < π.partialMonitorMass z.1 (cfg z.2) n l Q} ≤
      ENNReal.ofReal ((Real.exp (20*d*Real.log (2*d))*L+1)*Real.exp (-u)) := by
  intro L b Q
  have lp : 0≤L := Real.log_nonneg (by linarith only [ss])
  have u0 : 0≤u := by linarith only [up]
  have bp : 0≤b := by dsimp only [b]; positivity
  let cap (z : E × Ω) (n : ℕ) (l : ℝ) := bufferedEscapeCapacity μ cfg (ball o (4*R)) (ball o R) x s (π.partialHistory z.1 (cfg z.2) n l) m H
  let A := {z : E × Ω | ∃ (n : ℕ) (l : ℝ), protectedCount (π.queryTrace z.1 (cfg z.2)) n (ball o R)≤K ∧
    l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧ ENNReal.ofReal b<cap z n l}
  let B := {z : E × Ω | ∃ (n : ℕ) (l : ℝ), l ∈ Icc 0 ((π.queryTrace z.1 (cfg z.2) n).radius:ℝ) ∧
    (Real.exp 1-1)*volume.real (π.partialHistory z.1 (cfg z.2) n l ∩ Q)+u<π.partialCount z.1 (cfg z.2) n l Q}
  have ca : (ν.prod μ) A ≤ ENNReal.ofReal (Real.exp (20*d*Real.log (2*d))*L*Real.exp (-u)) :=
    buffered_capacity_bound hp hc hd o (4*R) π ν measurableSet_ball x ss inside mp mh even K up
  have cb : (ν.prod μ) B ≤ ENNReal.ofReal (Real.exp (-u)) :=
    π.regional_discovery_bound hp hc hd measurableSet_ball isBounded_ball ν measurableSet_ball u
  apply (measure_mono (t:=A ∪ B) ?_).trans ((measure_union_le A B).trans ((add_le_add ca cb).trans_eq ?_))
  · rintro z ⟨n,l,spend,range,vol,high⟩
    by_contra! neither
    let F := π.partialHistory z.1 (cfg z.2) n l
    have capBound : cap z n l≤ENNReal.ofReal b := le_of_not_gt fun hit => neither (Or.inl ⟨n,l,spend,range,hit⟩)
    have v : volume.real (cthickening 1 F ∩ Q)≤w*b := ENNReal.toReal_le_of_le_ofReal (mul_nonneg wp bp)
      (vol.trans ((mul_le_mul_right capBound _).trans_eq (ENNReal.ofReal_mul wp).symm))
    have count : (π.partialCount z.1 (cfg z.2) n l Q:ℝ)≤(Real.exp 1-1)*volume.real (F ∩ Q)+u :=
      le_of_not_gt fun hit => neither (Or.inr ⟨n,l,range,hit⟩)
    have sub : volume.real (F ∩ Q)≤volume.real (cthickening 1 F ∩ Q) := measureReal_mono
      (inter_subset_inter_left _ (self_subset_cthickening _)) (isBounded_ball.subset inter_subset_right).measure_lt_top.ne
    have positive : 0≤Real.exp 1-1 := by linarith only [Real.add_one_le_exp 1]
    change Real.exp 1*w*b+u<volume.real (cthickening 1 F ∩ Q)+_ at high
    nlinarith only [count,v,high,mul_le_mul_of_nonneg_left sub positive,mul_le_mul_of_nonneg_left v (Real.exp_pos 1).le]
  · rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]; congr 1; ring

end Capacity.Paper62.ProtectedPolicy
