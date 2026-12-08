import Paper62.FiniteExitCoupling
import Paper62.BlockExitCoupling
import Paper62.CutoffBlockFamily
import Capacity.BrownianVarianceReplacement

/-! Finite block embeddings at an arbitrary spatial scale on the original relative
Poisson innovation stream, with one Brownian path for all block prefixes. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal Function

namespace Capacity.Paper62

private theorem fresh_endpoint_product {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (a b k : ℕ) (c : ℝ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let ξ := (poissonGreedyLaw μ cfg 0).map (fun w => c • w b)
    let X (w : ℕ → Ω) (i : Fin k) := c • intervalEndpoint cfg (a+i.val*b) b w
    OrthogonallyInvariant ξ ∧ Measurable X ∧ P.map X = Measure.pi (fun _ : Fin k => ξ) := by
  intro P ξ X
  let ev (w : Path d) := c • w b
  have mev : Measurable ev := (measurable_pi_apply b).const_smul c
  have hm (s : ℕ) : Measurable (fun w => c • intervalEndpoint cfg s b w) :=
    mev.comp (measurable_intervalPath hc s)
  have hl (s : ℕ) : P.map (fun w => c • intervalEndpoint cfg s b w) = ξ := by
    change P.map (ev ∘ intervalPath cfg s) = _
    exact (Measure.map_map mev (measurable_intervalPath hc s)).symm.trans
      (congrArg (Measure.map ev) (intervalPath_law hp hc hd s))
  have hIso := scaled_intervalEndpoint_isotropic hp hc hd a b c
  change OrthogonallyInvariant (P.map (fun w => c • intervalEndpoint cfg a b w)) at hIso
  rw [hl a] at hIso
  refine ⟨hIso,measurable_pi_lambda _ fun i => hm (a+i.val*b),?_⟩
  let J (i : Fin k) := Finset.Ico (a+i.val*b) (a+i.val*b+b)
  have hdis : Pairwise (Disjoint on J) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hn
    obtain ⟨h₃,h₄⟩ := Finset.mem_Ico.mp hn'
    rcases lt_or_gt_of_ne hij with h | h
    · have H := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (Fin.lt_def.mp h))
      rw [Nat.succ_mul] at H
      omega
    · have H := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (Fin.lt_def.mp h))
      rw [Nat.succ_mul] at H
      omega
  have hind := iIndepFun_of_disjoint_innovations μ J hdis (fun i w => X w i)
    (fun i => hm (a+i.val*b)) (by
      intro i w v h
      apply congrArg (fun v : Space d => c • v)
      apply intervalEndpoint_congr cfg (a+i.val*b) b
      intro j hj
      exact h _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
  have mXi (i : Fin k) : AEMeasurable (fun w => X w i) P := (hm (a+i.val*b)).aemeasurable
  have joint : P.map X = Measure.pi (fun i => P.map (fun w => X w i)) :=
    iIndepFun.map_fun_eq_pi_map (f := fun i w => X w i) mXi hind
  have same : (fun i : Fin k => P.map (fun w => X w i)) = (fun _ => ξ) := funext fun i => hl (a+i.val*b)
  rw [joint,same]

/-- Embed all k consecutive fresh b-step endpoints at once. The coupling
keeps the full iid Poisson proposal stream. Each prefix sum equals the
Brownian position at its random clock, and all records have the iid law. -/
theorem fresh_blocks_embedding_on_stream {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (mcfg : Measurable cfg) (hd : 0 < d)
    {P : Measure Ξ} {B : ℝ≥0 → Ξ → Space d} (hB : StandardBrownianMotion B P) (a b k : ℕ) (c : ℝ) :
    let ν := Measure.infinitePi (fun _ : ℕ => μ)
    let ξ := (poissonGreedyLaw μ cfg 0).map (fun w => c • w b)
    let X (w : ℕ → Ω) (i : Fin k) := c • intervalEndpoint cfg (a+i.val*b) b w
    ∃ (Q : Measure (BrownianTrajectory d))
      (M : Measure ((ℕ → Ω) × ((Fin k → Space d) × BrownianTrajectory d))),
      StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q ∧ IsProbabilityMeasure M ∧
      HasLaw Prod.fst ν M ∧ HasLaw Prod.snd ((Measure.pi (fun _ => ξ)).prod Q) M ∧
      StandardBrownianMotion (fun t z => z.2.2 t) M ∧
      HasLaw (fun z => sampledSphereExitRecords z.2) (Measure.pi (fun _ => singleExitRecordLaw ξ Q)) M ∧
      ∀ᵐ z ∂M, (∀ i, (sampledSphereExitRecords z.2 i).2.2 = X z.1 i) ∧
        ∀ j : ℕ, exitPrefixSum (X z.1) j =
          (Real.sqrt d)⁻¹ • z.2.2 (exitPrefixSum (fun i => (sampledSphereExitRecords z.2 i).2.1) j) := by
  intro ν ξ X
  obtain ⟨C,hC,hc,_⟩ := standardBrownian_continuous_version hB
  let F (w : Ξ) : BrownianTrajectory d := ⟨_,hc w⟩
  let Q := P.map F
  have hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q :=
    standardBrownian_trajectory_law hC hc
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  obtain ⟨hi,mX,hX⟩ := fresh_endpoint_product hp mcfg hd a b k c
  let : IsProbabilityMeasure (poissonGreedyLaw μ cfg 0) := hp.greedyLaw_isProbabilityMeasure _
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map ((measurable_pi_apply b).const_smul c).aemeasurable
  obtain ⟨M,hM,hν,hS,hrec,he⟩ := finite_isotropic_exit_coupling (ν := ν) hQ hd hi X mX hX
  have hpath := (measurePreserving_snd (μ := Measure.pi (fun _ : Fin k => ξ)) (ν := Q)).comp_hasLaw hS
  have hG := hQ.pullback (measurable_snd.comp measurable_snd) hpath
  refine ⟨Q,M,hQ,hM,hν,hS,hG,hrec,?_⟩
  filter_upwards [he,hG.zero_ae] with z hz hzero
  refine ⟨hz,fun j => ?_⟩
  rw [← funext hz]
  exact successive_exit_prefix_position k (fun i => ‖z.2.1 i‖) z.2.2 hzero j

end Capacity.Paper62
