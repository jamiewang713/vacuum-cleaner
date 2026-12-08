import Paper62.FreshSuffixTest
import Paper62.BaseMaximalJoin
import Paper62.RouteComparison

/-! The integer-time comparison at a deterministic entrance cut, including the polynomial base scales. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace Capacity.Paper62

/-- Under a common joint law, charge the two errors once, including their possible dependence on
the prefix. The fresh path and the continued path are both functions of the original proposals. -/
theorem entrance_segment_comparison {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} {Q : Measure (Path d × BrownianTrajectory d)}
    {M : Measure ((ℕ → Ω) × BrownianTrajectory d)} {a T : ℕ} {σ u v : ℝ} {p q : ℝ≥0∞}
    (stream : HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M)
    (joint : HasLaw (fun z => (intervalPath cfg a z.1,z.2)) Q M)
    (join : (Measure.infinitePi (fun _ : ℕ => μ)) {w | ∃ j ≤ T, u < ‖intervalJoin cfg 0 a j w‖} ≤ p)
    (fresh : Q {z | ∃ j ≤ T, v < ‖z.1 j-σ • z.2 (j:ℕ)‖} ≤ q) :
    M {z | ∃ j ≤ T, u+v < dist (intervalEndpoint cfg 0 (a+j) z.1-intervalEndpoint cfg 0 a z.1)
      (σ • z.2 (j:ℕ))} ≤ p+q := by
  let E := {w | ∃ j ≤ T, u < ‖intervalJoin cfg 0 a j w‖}
  let F := {z : Path d × BrownianTrajectory d | ∃ j ≤ T, v < ‖z.1 j-σ • z.2 (j:ℕ)‖}
  let A : Set ((ℕ → Ω) × BrownianTrajectory d) := Prod.fst ⁻¹' E
  let B := (fun z : (ℕ → Ω) × BrownianTrajectory d => (intervalPath cfg a z.1,z.2)) ⁻¹' F
  have costA : M A ≤ p := (Measure.le_map_apply stream.aemeasurable E).trans
    ((congrArg (fun ν => ν E) stream.map_eq).le.trans join)
  have costB : M B ≤ q := (Measure.le_map_apply joint.aemeasurable F).trans
    ((congrArg (fun ν => ν F) joint.map_eq).le.trans fresh)
  apply le_trans (measure_mono (t:=A ∪ B) ?_) ((measure_union_le A B).trans (add_le_add costA costB))
  rintro z ⟨j,hj,far⟩
  by_cases bad : u < ‖intervalJoin cfg 0 a j z.1‖
  · exact Or.inl ⟨j,hj,bad⟩
  apply Or.inr
  refine ⟨j,hj,?_⟩
  have close := le_of_not_gt bad
  simp only [intervalJoin,zero_add,← dist_eq_norm] at close
  have tri := dist_triangle (intervalEndpoint cfg 0 (a+j) z.1-intervalEndpoint cfg 0 a z.1)
    (intervalEndpoint cfg a j z.1) (σ • z.2 (j:ℕ))
  rw [← dist_eq_norm]
  change v < dist (intervalEndpoint cfg a j z.1) (σ • z.2 (j:ℕ))
  linarith only [far,close,tri]

/-- The original walk continued past the cut has the two explicit base costs in Lemma 6.2.
The same physical diffusion works for all cuts and the Brownian test is independent of the prefix. -/
theorem entrance_base_comparison.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d},
        UnitPoissonCountLaw μ cfg → Measurable cfg →
        ∃ σ ∈ Icc (0.1:ℝ) 0.4, ∀ a : ℕ, ∃ M : Measure ((ℕ → Ω) × BrownianTrajectory d),
          IsProbabilityMeasure M ∧ HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M ∧
          StandardBrownianMotion (fun t z => z.2 t) M ∧
          IndepFun (fun z => fun j : Fin a => z.1 j.val) Prod.snd M ∧
          ∀ T : ℕ, 2 ≤ T → a+T ≤ baseHorizon α d →
            M {z | ∃ j ≤ T,
              26*unitVolumeRadius d*Real.log (2*((a+T:ℕ):ℝ))^2 +
              3000000000000*unitVolumeRadius d*(T:ℝ)^(1/3:ℝ)*Real.log (2*T)^6 <
              dist (intervalEndpoint cfg 0 (a+j) z.1-intervalEndpoint cfg 0 a z.1) (σ • z.2 (j:ℕ))} ≤
              5*ENNReal.ofReal (Real.exp (-(Real.log (2*((a+T:ℕ):ℝ)))^2))+
                ENNReal.ofReal (6*Real.exp (-(Real.log (2*T))^2)) := by
  obtain ⟨h₀,h₀p,b⟩ := base_maximal_join.{u}
  obtain ⟨c,H,cp,Hp,p⟩ := proposition_two_one.{u}
  refine ⟨min h₀ H,lt_min h₀p Hp,?_⟩
  intro h₁ h₁p bound α αp small
  filter_upwards [b h₁ h₁p (bound.trans (min_le_left ..)) α αp small,
    p h₁ h₁p (bound.trans (min_le_right ..)) α αp small,route_diffusion_interval cp,
    eventually_ge_atTop 1] with d joins brown interval hd
  intro Ω _ μ _ cfg hp hc
  let N := baseHorizon α d
  let L := Nat.log 2 ⌊Real.exp (Real.exp (α*d))⌋₊+1
  have dyad : 2^L=N := rfl
  obtain ⟨_,_,_,coef,comparison⟩ := brown hp
  obtain ⟨Q,prob,walk,br,error⟩ := comparison L dyad.le
  let σ := Real.sqrt ((∫ w, ‖w N‖^2 ∂poissonGreedyLaw μ cfg 0)/(N:ℝ))/Real.sqrt d
  refine ⟨σ,interval _ (coef N (show 1 ≤ N from dyad ▸ Nat.one_le_two_pow) le_rfl),?_⟩
  intro a
  obtain ⟨M,hM,stream,B,fresh,ind⟩ := fresh_suffix_path_coupling hp hc hd walk br a
  refine ⟨M,hM,stream,B,ind,?_⟩
  intro T two full
  exact entrance_segment_comparison stream fresh (joins hp hc 0 a T (by omega) full)
    (error T two (dyad ▸ (show T ≤ N by omega)))

end Capacity.Paper62

