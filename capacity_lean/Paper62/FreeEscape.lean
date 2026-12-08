import Paper62.FreeStepMoments

/-! A positive chance of diffusive displacement for the history-free walk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "Stream" => ℕ → Ω × sphere (0 : Space d) 1

theorem freeBlockEndpoint_measurable {config : Ω → Configuration d} (hc : Measurable config) (a : ℝ) (b n : ℕ) :
    Measurable (freeBlockEndpoint a config b n) :=
  Finset.measurable_fun_sum _ (fun j _ => cutoffBlockState_measurable a hc (b+j) (b+j+1))

omit [MeasurableSpace Ω] in
theorem freeBlockEndpoint_le {a : ℝ} (ha : 0 ≤ a) (config : Ω → Configuration d) (b n : ℕ) (w : Stream) :
    ‖freeBlockEndpoint a config b n w‖ ≤ (n : ℝ)*(1.05*a) := by
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (g := fun _ => 1.05*a) (fun j _ => ?_)).trans_eq (by simp)
  have h := (cutoffStep_invariants ha (0,∅) (config (w (b+j)).1) ((w (b+j)).2)).1
  change dist (freeCutoffIncrement a (config (w (b+j)).1) _) 0 ≤ _ at h
  simpa only [cutoffBlockState,Nat.add_sub_cancel_left,sampledCutoffRun,cutoffRun,freeCutoffIncrement,
    noiseTail,Nat.add_zero,dist_zero_right] using h

theorem freeBlockEndpoint_moments {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hd : 0 < d) (hp : UnitPoissonCountLaw μ config) (hc : Measurable config) (b n : ℕ) :
    let a := unitVolumeRadius d
    let π := cutoffInnovationLaw hd μ
    let Z := freeBlockEndpoint a config b
    ((n : ℝ)*(a^2/4) ≤ ∫ w, ‖Z n w‖^2 ∂π) ∧
      ((∫ w, ‖Z n w‖^2 ∂π) ≤ n*(1.05*a)^2) ∧
      ((∫ w, ‖Z n w‖^4 ∂π) ≤ 3*(n : ℝ)^2*(1.05*a)^4) := by
  intro a π Z
  have ha : 0 < a := unitVolumeRadius_pos d
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => ν)))
  let U (i : ℕ) (w : Stream) := (cutoffBlockState a config i w (i+1)).1
  have hU (i : ℕ) : Measurable (U i) := cutoffBlockState_measurable a hc i (i+1)
  have hUn (i : ℕ) (w : Stream) : ‖U i w‖ ≤ 1.05*a := by
    have h := freeBlockEndpoint_le ha.le config i 1 w
    simpa [freeBlockEndpoint,U] using h
  have hZ (i : ℕ) : Measurable (Z i) := freeBlockEndpoint_measurable hc a b i
  have hsym (i : ℕ) : π.map (fun w => -U i w) = π.map (U i) := by
    let Y := fun w => (sampledCutoffRun a config (0,∅) w 1).1
    have he : π.map (U i) = π.map Y := by
      have hfun : U i = Y ∘ noiseTail i := by funext w; simp [U,Y,cutoffBlockState]
      rw [hfun,← Measure.map_map (sampledCutoffRun_tip_measurable a hc (0,∅) MeasurableSet.empty 1) (measurable_noiseTail i),
        show π.map (noiseTail i) = π from noiseTail_law ν i]
    let T := (LinearIsometryEquiv.neg ℝ : Space d ≃ₗᵢ[ℝ] Space d)
    change π.map (T ∘ U i) = _
    rw [← Measure.map_map T.continuous.measurable (hU i),he]
    exact cutoff_endpoint_isotropic hd a hp hc 1 T
  induction n with
  | zero => simp [Z,freeBlockEndpoint]
  | succ n ih =>
    let g := U (b+n)
    have hind : IndepFun (Z n) g π := by
      apply indepFun_of_disjoint_innovations ν (s := Finset.Ico b (b+n)) (t := Finset.Ico (b+n) (b+n+1))
        (Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_Ico.mp h₁).2.not_ge (Finset.mem_Ico.mp h₂).1)
        (hZ n) (hU _)
      · intro w v h
        apply Finset.sum_congr rfl
        intro j hj
        exact congrArg Prod.fst (cutoffBlockState_interval_congr a config (fun i hi =>
          h i (Finset.Ico_subset_Ico (by omega) (by have := Finset.mem_range.mp hj; omega) hi)))
      · exact fun _ _ h => congrArg Prod.fst (cutoffBlockState_interval_congr a config h)
    have hz : (∫ w, Z n w ∂π) = 0 := by
      change (∫ w, ∑ j ∈ Finset.range n, U (b+j) w ∂π) = 0
      rw [integral_finsetSum _ (fun j _ => (cutoffBlock_tip_centered hd ha.le hp hc (b+j) (b+j+1)).1)]
      exact Finset.sum_eq_zero (fun j _ => (cutoffBlock_tip_centered hd ha.le hp hc (b+j) (b+j+1)).2)
    have hZLp : MemLp (Z n) 2 π := MemLp.of_bound (hZ n).aestronglyMeasurable _
      (ae_of_all _ (freeBlockEndpoint_le ha.le config b n))
    have hgLp : MemLp g 2 π := MemLp.of_bound (hU _).aestronglyMeasurable _ (ae_of_all _ (hUn _))
    have hadd (w : Stream) : Z (n+1) w = Z n w + g w := Finset.sum_range_succ .. 
    have h₂ := independent_centered_second_add hZLp hgLp hind hz
    have h₄ := independent_symmetric_fourth_step (hZ n) (hU _) hind (hsym _)
      (freeBlockEndpoint_le ha.le config b n) (hUn _)
    have hlo : a^2/4 ≤ ∫ w, ‖g w‖^2 ∂π := free_step_second_lower hd hp hc (b+n)
    have hhi : (∫ w, ‖g w‖^2 ∂π) ≤ (1.05*a)^2 :=
      (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (integrable_const _)
        (ae_of_all _ (fun w => pow_le_pow_left₀ (norm_nonneg _) (hUn (b+n) w) 2))).trans_eq (by simp)
    simp only [hadd,h₂,Nat.cast_succ]
    refine ⟨by linarith only [ih.1,hlo],by linarith only [ih.2.1,hhi],?_⟩
    linarith only [h₄,ih.2.2,mul_le_mul_of_nonneg_left ih.2.1 (show 0 ≤ 6*(1.05*a)^2 by positivity),
      show 0 ≤ (1.05*a)^4 by positivity]

theorem freeBlockEndpoint_escape {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hd : 0 < d) (hp : UnitPoissonCountLaw μ config) (hc : Measurable config) (b n : ℕ) (hn : 1 ≤ n) :
    let a := unitVolumeRadius d
    let π := cutoffInnovationLaw hd μ
    1/268 ≤ π.real {w | a*Real.sqrt n/3 ≤ ‖freeBlockEndpoint a config b n w‖} := by
  intro a π
  let Z := freeBlockEndpoint a config b n
  let v := ∫ w, ‖Z w‖^2 ∂π
  have ha : 0 < a := unitVolumeRadius_pos d
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure π := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : ℕ => μ.prod (uniformDirection d))))
  obtain ⟨hlo,_,h₄⟩ := freeBlockEndpoint_moments hd hp hc b n
  change (n : ℝ)*(a^2/4) ≤ v at hlo
  have hv : 0 < v := lt_of_lt_of_le (by positivity : 0 < (n : ℝ)*(a^2/4)) hlo
  have hmoment : (∫ w, ‖Z w‖^4 ∂π) ≤ 67*v^2 := h₄.trans (by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)*(a^2/4)) hlo 2
    linarith only [h,show 0 ≤ (n : ℝ)^2*a^4 by positivity])
  have hm (q : ℕ) : Integrable (fun w => ‖Z w‖^q) π := by
    apply (integrable_const (((n : ℝ)*(1.05*a))^q)).mono' ((freeBlockEndpoint_measurable hc a b n).norm.pow_const q).aestronglyMeasurable
    exact ae_of_all _ (fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (freeBlockEndpoint_le ha.le config b n w) q)
  apply (square_tail_lower_of_fourth_moment π (freeBlockEndpoint_measurable hc a b n).norm (hm 2) (hm 4) hv rfl hmoment).trans
  refine measureReal_mono (μ := π) ?_ (measure_ne_top π _)
  intro w hw
  change v/2 ≤ ‖Z w‖^2 at hw
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  linarith

end Capacity.Paper62
