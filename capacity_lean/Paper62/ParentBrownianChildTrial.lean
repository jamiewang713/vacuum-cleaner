import Paper62.ParentBrownianTrialWindow
import Paper62.ChildBrownianAvoidance
import Paper62.ChildBrownianAvoidanceScales

/-! The Brownian part of the conditional trial on pages 24–25, at its exact
integer lags with every selected doubled core enlarged by the coupling error. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Classical Topology
namespace Capacity.Paper62

theorem parent_brownian_child_trial :
    ∃ p : ℝ, 0<p ∧ p≤1 ∧ ∀ (α a C : ℝ), 0<α → 0≤a → 0<C → ∀ᶠ d : ℕ in atTop,
      ∀ T : ℕ, baseHorizon α d<T →
      let R := ⌊Real.sqrt T/10⌋₊
      let δ := ((1/(10*((d:ℝ)+a+1)))/100)/(10*((d:ℝ)+1))
      let r := ⌈(R:ℝ)^δ⌉₊
      let k := ⌈20*δ⁻¹^2*Real.log R⌉₊
      let b := ⌊(r:ℝ)^(0.1:ℝ)⌋₊
      let m := ⌈40*(r:ℝ)^2⌉₊
      let H := 2*⌈(R:ℝ)^2/(d:ℝ)^2⌉₊
      ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
      ∀ {ι : Type*} (S : Finset ι) (c : ι → Space d) (i₀ : ι), S.card=k →
      (∀ i∈S, i≠i₀ → (r:ℝ)*(Real.log R)^2≤dist (c i₀) (c i)) →
      ∀ {σ : ℝ}, σ∈Icc 0.1 0.4 → ∀ o w v : Space d, dist w o≤(R:ℝ)+R/d →
      dist w (c i₀)≤2*(r:ℝ) → dist v w≤(r:ℝ)/10 →
      p≤Q.real {f | (∀ j∈Finset.Icc b H, dist (v+σ • f (j-b:ℕ)) w<0.8*(R:ℝ)) ∧
        (∀ j∈Finset.Icc (H/2) H, dist (v+σ • f (j-b:ℕ)) o≤(R:ℝ)-R/d) ∧
        ∀ i∈S, ∀ j∈Finset.Icc m H, 2*(r:ℝ)+C*(j:ℝ)^(0.48:ℝ)<dist (v+σ • f (j-b:ℕ)) (c i)} := by
  obtain ⟨p,pp,pu,inward⟩ := parent_brownian_trial_window.{0}
  refine ⟨p/2,by positivity,by linarith only [pu,pp],?_⟩
  intro α a C hp ap cp
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).eventually (gt_mem_nhds (show 0<p/8 by positivity)))
  filter_upwards [inward α a hp ap,child_brownian_avoidance_scales hp ap cp,
    child_brownian_avoidance,eventually_ge_atTop (N+5)] with d inward costs avoid hd
  intro T beyond R δ r k b m H Q hQ ι S c i₀ card sep σ diff o w v start core burn
  let := hQ.gaussian.isProbabilityMeasure
  obtain ⟨rp,Bl,bt,time,budget⟩ := costs T beyond
  let t : ℝ≥0 := (m-b:ℕ)
  let F := {f : BrownianTrajectory d | ∃ i∈S, ∃ u : ℝ≥0, t≤u ∧
    dist (v+σ • f u) (c i)≤2*(r:ℝ)+C*(((b:ℝ≥0)+u:ℝ≥0):ℝ)^(0.48:ℝ)}
  have near : dist v (c i₀)≤3*(r:ℝ) := by linarith only [dist_triangle v w (c i₀),burn,core,rp]
  have bt' : (b:ℝ≥0)≤t := Nat.cast_le.mpr (show b≤m-b from bt)
  have small := avoid hQ S c i₀ v rp Bl cp diff.1 near sep (b:ℝ≥0) t bt' time
  change Q F≤_ at small
  rw [card] at small
  have cost := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (small.trans (ENNReal.ofReal_le_ofReal budget)))
  rw [ENNReal.toReal_ofReal (by positivity)] at cost
  have low := inward T beyond hQ (fun f => f.continuous) diff o w v start burn
  let A := {f : BrownianTrajectory d | (∀ j∈Finset.Icc b H, dist (v+σ • f (j-b:ℕ)) w<0.8*(R:ℝ)) ∧
    (∀ j∈Finset.Icc (H/2) H, dist (v+σ • f (j-b:ℕ)) o≤(R:ℝ)-R/d) ∧
    ∀ i∈S, ∀ j∈Finset.Icc m H, 2*(r:ℝ)+C*(j:ℝ)^(0.48:ℝ)<dist (v+σ • f (j-b:ℕ)) (c i)}
  have inc : {f : BrownianTrajectory d | (∀ j∈Finset.Icc b H, dist (v+σ • f (j-b:ℕ)) w<0.8*(R:ℝ)) ∧
        ∀ j∈Finset.Icc (H/2) H, dist (v+σ • f (j-b:ℕ)) o≤(R:ℝ)-R/d} ⊆ A ∪ F := by
    rintro f ⟨motion,inside⟩
    by_cases bad : f∈F
    · exact Or.inr bad
    refine Or.inl ⟨motion,inside,?_⟩
    intro i hi j hj
    have mj := (Finset.mem_Icc.mp hj).1
    change b≤m-b at bt
    have bj : b≤j := by omega
    have tu : t≤((j-b:ℕ):ℝ≥0) := Nat.cast_le.mpr (Nat.sub_le_sub_right mj b)
    apply lt_of_not_ge; intro hit
    apply bad
    refine ⟨i,hi,_,tu,?_⟩
    simpa only [← Nat.cast_add,show b+(j-b)=j by omega,NNReal.coe_natCast] using hit
  have total := low.trans ((measureReal_mono (μ:=Q) inc (measure_ne_top Q _)).trans (measureReal_union_le A F))
  change p/2≤Q.real A
  change Q.real F≤_ at cost
  linarith only [total,cost,hN (d-5) (by omega)]

end Capacity.Paper62

