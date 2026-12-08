import Paper62.PhysicalClockRecords
import Paper62.FreshBlockEmbedding
import Paper62.VectorBrownianExistence

/-! The original innovation coupling and the accumulated physical clock on p. 18. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

/-- All full blocks of the fixed horizon use one Brownian path. Its positions
at successive exit times equal the sums of the fresh endpoints. The maximum
clock deviation and the total bias are controlled on this coupling. -/
theorem induction_clock_coupling.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α A B h : ℝ, 0 < α → 20*α < h₁ → 0 ≤ A → 0 ≤ B → 0 < h → 6*h < Real.log 1.02 →
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, baseHorizon α d < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
      UnitPoissonCountLaw μ cfg → Measurable cfg →
      let ε := 1/(1000*((d:ℝ)+B+1))
      (∀ j ∈ Finset.Ioc (d^100) (n-1), poissonGreedyLaw μ cfg 0 {Y | ‖Y j‖ ≤ (j:ℝ)^(1/4:ℝ)} ≤ ENNReal.ofReal (((j:ℝ)^10)⁻¹)) →
      earlierCoreWindows μ cfg (baseHorizon α d) n A (Real.exp (h*d)) ε (ε/(10*(d+1))) →
      ∀ s : ℕ, let z := Real.log (2*(n:ℝ))
      let b : ℕ := 2^⌊(3/4)*(Real.log n/Real.log 2)⌋₊
      let k := n/b
      let L := 160000*(d:ℝ)^4*b*z^9
      let ν := poissonGreedyLaw μ cfg 0
      let ξ := ν.map (fun Y => Y b)
      let mean := ∫ Y, ‖Y b‖^2 ∂ν
      let X (w : ℕ → Ω) (i : Fin k) := intervalEndpoint cfg (s+i.val*b) b w
      ∃ (Q : Measure (BrownianTrajectory d))
        (M : Measure ((ℕ → Ω) × ((Fin k → Space d) × BrownianTrajectory d))),
        StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q ∧ IsProbabilityMeasure M ∧
        HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
        HasLaw Prod.snd ((Measure.pi (fun _ : Fin k => ξ)).prod Q) M ∧
        StandardBrownianMotion (fun t w => w.2.2 t) M ∧
        HasLaw (fun w => sampledSphereExitRecords w.2) (Measure.pi (fun _ => singleExitRecordLaw ξ Q)) M ∧
        (∀ᵐ w ∂M, (∀ i, (sampledSphereExitRecords w.2 i).2.2 = X w.1 i) ∧
          ∀ j : ℕ, exitPrefixSum (X w.1) j = (Real.sqrt d)⁻¹ • w.2.2
            (exitPrefixSum (fun i => (sampledSphereExitRecords w.2 i).2.1) j)) ∧
        (k:ℝ)*|mean-∫ v, min (v.2.1:ℝ) L ∂singleExitRecordLaw ξ Q| ≤ (n:ℝ)⁻¹ ∧
        M {w | 25*L*Real.sqrt k*z < clockDeviation (fun i => ((sampledSphereExitRecords w.2 i).2.1:ℝ)) mean} ≤
          ENNReal.ofReal (102*Real.exp (-(Real.log n)^2/32000)) := by
  obtain ⟨H,hH,clocks⟩ := induction_block_exit_clock.{u,0}
  refine ⟨H,hH,?_⟩
  intro h₁ h₁p small α A B h hα sep hA hB hh gap
  filter_upwards [clocks h₁ h₁p small α A B h hα sep hA hB hh gap,
    free_window_log_size hα (10^9) (by positivity),eventually_ge_atTop 1] with d clocks size hd
  intro n hn Ω _ μ _ cfg hp hc ε prior windows s z b k L ν ξ mean X
  let := hp.greedyLaw_isProbabilityMeasure (0:Space d)
  have big : 10^12*((d:ℝ)+1) ≤ Real.log n := by
    nlinarith only [size n hn,Nat.cast_nonneg (α:=ℝ) d]
  have large : 10^12 ≤ Real.log n := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have bn := (induction_block_scales hd big).2.1
  change b ≤ n at bn
  have bp : 0 < b := Nat.two_pow_pos _
  have np := bp.trans_le bn
  have kp : 0 < k := Nat.div_pos bn bp
  have kn : k ≤ n := Nat.div_le_self .. 
  have dn : d ≤ n := by
    have h' := Real.add_one_le_exp (Real.log n)
    rw [Real.exp_log (Nat.cast_pos.mpr np)] at h'
    exact_mod_cast (show (d:ℝ) ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have z₁ : 1 ≤ z := by
    dsimp only [z]; rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr np.ne')]
    linarith [Real.log_two_gt_d9]
  have L₁ : 1 ≤ L := by
    have dp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    dsimp only [L]
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ z₁)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ dp)) (by exact_mod_cast bp)
  obtain ⟨P,W,_,hW⟩ := exists_standard_brownian_motion d
  have emb := fresh_blocks_embedding_on_stream hp hc hd hW s b k 1
  simp only [one_smul] at emb
  obtain ⟨Q,M,hQ,hM,stream,pair,br,record,ends⟩ := emb
  obtain ⟨_,av,rms,tail⟩ := clocks n hn hp hc prior windows hQ
  have est := physical_clock_records_deviation hd np dn bn kn kp large ν hQ L₁ av rms tail
  exact ⟨Q,M,hQ,hM,stream,pair,br,record,ends,est.1,est.2 record⟩

end Capacity.Paper62
