import Paper62.OrdinaryBase

/-! Deterministic joins of the original walk on the shared proposal stream. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

/-- The full interval and its fresh suffix need only two transfers from
the cutoff stream: the full interval already contains its own first piece. -/
theorem ordinary_join_tail_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      ∀ start b l : ℕ, b+l ≤ N → ∀ k : ℕ,
      (Measure.infinitePi (fun _ : ℕ => μ))
        {w | 2*(1.05*a)*k < ‖intervalJoin config start b l w‖} ≤
        (1/2 : ℝ≥0∞)^k + 4*ENNReal.ofReal (Real.exp (-Real.log (4*N)^8)) := by
  obtain ⟨ha,hpa,hagr⟩ := ordinary_cutoff_agreement_through_base.{u}
  obtain ⟨hr,hpr,hret⟩ := cutoff_return_through_base.{u}
  obtain ⟨ht,hpt,htail⟩ := cutoff_join_estimate.{u}
  refine ⟨min ha (min hr ht),lt_min hpa (lt_min hpr hpt),?_⟩
  intro h₁ hp₁ hh α hα hhα
  have hh' := hh.trans (min_le_right ..)
  filter_upwards [hagr h₁ hp₁ (hh.trans (min_le_left ..)) α hα hhα,
    hret h₁ hp₁ (hh'.trans (min_le_left ..)) α hα hhα,
    htail h₁ hp₁ (hh'.trans (min_le_right ..)) α hα hhα, eventually_ge_atTop 4000000]
    with d hagr hret htail hdim
  intro Ω _ μ _ config hp hc a N start b l hlen k
  have hd : 0 < d := by omega
  let := uniformDirection_probability hd
  let P := cutoffInnovationLaw hd μ
  let f (w : ℕ → Ω × sphere (0 : Space d) 1) (j : ℕ) := (w j).1
  let Δ := ENNReal.ofReal (Real.exp (-Real.log (4*N)^8))
  let Y := sampledCutoffRun a config (0,∅)
  let E := {w | ∃ j ≤ N, intervalPath config 0 (f w) j ≠ (Y w j).1}
  have hE : P E ≤ Δ := (measure_mono (fun _ h => Or.inr h)).trans (hagr hd hp hc)
  have hshift (s : ℕ) : P ((noiseTail s) ⁻¹' E) ≤ Δ :=
    (show MeasurePreserving (noiseTail s) P P from
      ⟨measurable_noiseTail s,noiseTail_law (μ.prod (uniformDirection d)) s⟩).measure_preimage_le E |>.trans hE
  have hN₁ : 1 ≤ N := by
    dsimp [N,baseHorizon]
    exact one_le_pow₀ (by decide)
  have hlow (j : ℕ) (hj : d^100 ≤ j) (hjN : j < N) :
      P {w | ‖(Y w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤ ENNReal.ofReal (((j : ℝ)^10)⁻¹) := by
    have h := (hret hd hp hc j hj hjN.le 0).trans (ENNReal.ofReal_le_ofReal (cutoff_return_scales hdim hj).2.2)
    simpa [mem_closedBall,dist_zero_right] using h
  have ht := (htail hd hp hc N hN₁ (baseHorizon_spec α d).2 N le_rfl hlow start b l hlen).1 k
  let T := {w | 2*(1.05*a)*k < ‖cutoffJoin a config start b l w‖}
  let J := {w | 2*(1.05*a)*k < ‖intervalJoin config start b l w‖}
  have hm (s n : ℕ) : Measurable (intervalEndpoint config s n) :=
    (measurable_pi_apply n).comp (measurable_intervalPath hc s)
  have hJ : MeasurableSet J := measurableSet_lt measurable_const
    (((hm start (b+l)).sub (hm start b)).sub (hm (start+b) l)).norm
  have hf : Measurable f := measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j))
  have hmap : P.map f = Measure.infinitePi (fun _ : ℕ => μ) := by
    simpa [P,f,cutoffInnovationLaw] using Measure.infinitePi_map_pi
      (fun _ : ℕ => μ.prod (uniformDirection d)) (f := fun _ => Prod.fst) (fun _ => measurable_fst)
  change (Measure.infinitePi (fun _ : ℕ => μ)) J ≤ _
  rw [← hmap,Measure.map_apply hf hJ]
  have he (w : ℕ → Ω × sphere (0 : Space d) 1) (s : ℕ) (hs : noiseTail s w ∉ E) (j : ℕ) (hj : j ≤ N) :
      intervalEndpoint config s j (f w) = (Y (noiseTail s w) j).1 := by
    have hh : intervalPath config 0 (f (noiseTail s w)) j = (Y (noiseTail s w) j).1 :=
      not_ne_iff.mp (fun hn => hs ⟨j,hj,hn⟩)
    simpa only [intervalEndpoint,intervalPath,f,noiseTail,Nat.zero_add] using hh
  have hsub : f ⁻¹' J ⊆ T ∪ ((noiseTail start) ⁻¹' E ∪ (noiseTail (start+b)) ⁻¹' E) := by
    intro w hw
    by_cases hs : noiseTail start w ∈ E
    · exact Or.inr (Or.inl hs)
    by_cases hsb : noiseTail (start+b) w ∈ E
    · exact Or.inr (Or.inr hsb)
    left
    have hjoin : intervalJoin config start b l (f w) = cutoffJoin a config start b l w := by
      simp only [intervalJoin,cutoffJoin,cutoffBlockState,he w start hs (b+l) hlen,
        he w start hs b (by omega),he w (start+b) hsb l (by omega),
        show start+b+l-start = b+l by omega, Nat.add_sub_cancel_left, Y]
    change 2*(1.05*a)*k < ‖intervalJoin config start b l (f w)‖ at hw
    change 2*(1.05*a)*k < ‖cutoffJoin a config start b l w‖
    exact hjoin ▸ hw
  apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
  have h := (measure_union_le _ _).trans (add_le_add (hshift start) (hshift (start+b)))
  apply (add_le_add ht h).trans
  have hε : ENNReal.ofReal (Real.exp (-2*Real.log (4*N)^8)) ≤ Δ :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      linarith only [show 0 ≤ Real.log (4*N)^8 by positivity]))
  calc
    _ ≤ (1/2 : ℝ≥0∞)^k + 2*Δ + (Δ+Δ) := by gcongr
    _ = _ := by ring

end Capacity.Paper62
