import Paper62.BlockClockDeviation
import Paper62.BrownianWindow

/-! Spatial comparison on the embedded grid, including deterministic times
between neighboring grid points. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Capacity.Paper62

private theorem window_point_bound {d : ℕ} {u H s : ℝ≥0} (f : BrownianTrajectory d)
    (hs : s ∈ Icc (u-H) (u+H)) :
    ‖(Real.sqrt d)⁻¹ • (f s-f u)‖ ≤ trajectoryWindowMaximum u H f := by
  let W : C(Icc (u-H) (u+H),Space d) :=
    ⟨fun t => f t-f u,(f.continuous.comp continuous_subtype_val).sub continuous_const⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (W.norm_coe_le_norm ⟨s,hs⟩) (Real.sqrt_nonneg _)

/-- When all clock readings are within H of their deterministic centers,
all corresponding positions can be compared with every time in the same
windows. The only added exception is the unconditional Brownian window tail. -/
theorem brownian_grid_clock_comparison {d : ℕ} {Q : Measure (BrownianTrajectory d)}
    (hQ : StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q)
    (hd : 0 < d) {Z : Type*} [MeasurableSpace Z] {M : Measure Z} {B : Z → BrownianTrajectory d}
    (hB : HasLaw B Q M) {k m : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) (u : ℕ → ℝ≥0)
    (S : Z → ℕ → ℝ≥0) {H : ℝ≥0} (hH : 0 < H) {p : ℝ} (hp : 2 ≤ p)
    (hlog : 2*Real.log (2*m) ≤ p) {δ : ℝ≥0∞}
    (hclock : M {w | ∃ i ≤ k, S w i ∉ Icc (u i-H) (u i+H)} ≤ δ) :
    M {w | ∃ i ≤ k, ∃ s ∈ Icc (u i-H) (u i+H),
        1024*Real.exp 1*Real.sqrt (H*p) < ‖(Real.sqrt d)⁻¹ • (B w (S w i)-B w s)‖} ≤
      δ + .ofReal (Real.exp (-p)) := by
  let W (f : BrownianTrajectory d) := (Finset.range (k+1)).sup' Finset.nonempty_range_add_one
    (fun i => trajectoryWindowMaximum (u i) H f)
  have mW : Measurable W := by
    have h := Finset.measurable_sup' (s := Finset.range (k+1)) Finset.nonempty_range_add_one
      (f := fun i => trajectoryWindowMaximum (d := d) (u i) H) (fun i _ => (continuous_trajectoryWindowMaximum _ _).measurable)
    change Measurable (fun f => ((Finset.range (k+1)).sup' Finset.nonempty_range_add_one
      (fun i => trajectoryWindowMaximum (d := d) (u i) H)) f) at h
    simpa only [W,Finset.sup'_apply] using h
  have hp' : 0 < p := by linarith
  have ht : 0 < (H : ℝ) := hH
  let R := 512*Real.sqrt (H*p)
  have hR : 0 < R := by dsimp [R]; positivity
  have hb := exp_tail_of_Lp (f := W) mW.aestronglyMeasurable hp' hR
    (brownian_grid_windows_Lp hQ hd hm hk u H hp hlog)
  let bad := {f : BrownianTrajectory d | Real.exp 1*R < ‖W f‖}
  have mb : MeasurableSet bad := measurableSet_lt measurable_const mW.norm
  have hb' : M (B ⁻¹' bad) ≤ .ofReal (Real.exp (-p)) := by
    rwa [← Measure.map_apply_of_aemeasurable hB.aemeasurable mb,hB.map_eq]
  apply (measure_mono (t := {w | ∃ i ≤ k, S w i ∉ Icc (u i-H) (u i+H)} ∪ B ⁻¹' bad) ?_).trans
    ((measure_union_le _ _).trans (add_le_add hclock hb'))
  rintro w ⟨i,hi,s,hs,hlarge⟩
  by_cases hx : S w i ∈ Icc (u i-H) (u i+H)
  · right
    have hle : trajectoryWindowMaximum (u i) H (B w) ≤ W (B w) :=
      Finset.le_sup' (fun j => trajectoryWindowMaximum (u j) H (B w)) (Finset.mem_range.mpr (by omega : i < k+1))
    have h₁ := (window_point_bound (B w) hx).trans hle
    have h₂ := (window_point_bound (B w) hs).trans hle
    let c := (Real.sqrt d)⁻¹
    have hΔ := norm_sub_le (c • (B w (S w i)-B w (u i))) (c • (B w s-B w (u i)))
    rw [← smul_sub,sub_sub_sub_cancel_right] at hΔ
    change Real.exp 1*R < ‖W (B w)‖
    apply lt_of_lt_of_le _ (Real.le_norm_self _)
    dsimp only [R]
    change 1024*Real.exp 1*Real.sqrt (H*p) < ‖c • (B w (S w i)-B w s)‖ at hlarge
    change ‖c • _‖ ≤ _ at h₁ h₂
    linarith only [hΔ,hlarge,h₁,h₂]
  · exact Or.inl ⟨i,hi,hx⟩

/-- On one original-walk coupling fixed before p, the sum of the first
i block endpoints is close to the Brownian position at every time in
the corresponding deterministic window, simultaneously for all i. -/
theorem fresh_blocks_grid_comparison_through_base.{u,v} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
      (hp : UnitPoissonCountLaw μ cfg) {Ξ : Type v} [MeasurableSpace Ξ]
      {P : Measure Ξ} {B : ℝ≥0 → Ξ → Space d}, StandardBrownianMotion B P →
      letI := hp.completion.isProbabilityMeasure
      let cfg' : NullMeasurableSpace Ω μ → Configuration d := cfg
      let ν := Measure.infinitePi (fun _ : ℕ => μ.completion)
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      let walk := poissonGreedyLaw μ cfg 0
      ∀ l b k : ℕ, 1 ≤ b → 1 ≤ k → b*k ≤ N →
      let X (w : ℕ → NullMeasurableSpace Ω μ) (i : Fin k) := a⁻¹ • intervalEndpoint cfg' (l+i.val*b) b w
      let u (i : ℕ) := (i : ℝ≥0)*((∫ w, ‖w b‖^2 ∂walk)/a^2).toNNReal
      ∃ M : Measure ((ℕ → NullMeasurableSpace Ω μ) × ((Fin k → Space d) × BrownianTrajectory d)),
        IsProbabilityMeasure M ∧ HasLaw Prod.fst ν M ∧
        StandardBrownianMotion (fun t z => z.2.2 t) M ∧
        ∀ p : ℝ, 2 ≤ p → 2*Real.log (2*(b*k : ℕ)) ≤ p → 2*p ≤ 100*Real.log (4*N)^2 →
        ∀ H : ℝ≥0, Real.exp 1*(1061683200*b*Real.sqrt k*p^4*Real.sqrt p) ≤ H →
        M {z | ∃ i ≤ k, ∃ s ∈ Icc (u i-H) (u i+H),
          1024*Real.exp 1*Real.sqrt (H*p) <
            ‖exitPrefixSum (X z.1) i-(Real.sqrt d)⁻¹ • z.2.2 s‖} ≤ 2*ENNReal.ofReal (Real.exp (-p)) := by
  obtain ⟨h₀,h₀p,hclock⟩ := fresh_block_clock_deviation_through_base.{u,u}
  refine ⟨h₀,h₀p,?_⟩
  intro h₁ hp₁ hh α hα hhα
  filter_upwards [hclock h₁ hp₁ hh α hα hhα,eventually_ge_atTop 1] with d hclock hd
  intro Ω _ μ cfg hp Ξ _ P B hB
  let := hp.completion.isProbabilityMeasure
  intro cfg' ν a N walk l b k hb hk hN X u
  obtain ⟨Q,M,hQ,hM,hν,hpair,hB',hrec,hprefix⟩ := fresh_blocks_exit_embedding hp hd hB l b k
  refine ⟨M,hM,hν,hB',?_⟩
  intro p h₂ hlog hup H hH
  let ξ := walk.map (fun w => a⁻¹ • w b)
  let V := fun z : (ℕ → NullMeasurableSpace Ω μ) × ((Fin k → Space d) × BrownianTrajectory d) =>
    sampledSphereExitRecords z.2
  let S := fun z i => exitPrefixSum (fun j : Fin k => (V z j).2.1) i
  let mean := (∫ w, ‖w b‖^2 ∂walk)/a^2
  let K := 1061683200*b*Real.sqrt k*p^4*Real.sqrt p
  have hp' : 0 < p := by linarith
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hHpos : 0 < H := by
    change 0 < (H : ℝ)
    exact lt_of_lt_of_le (by positivity) hH
  have hmean : 0 ≤ mean := div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)
  have hu (i) : (u i : ℝ) = (i : ℝ)*mean := by simp [u,mean,Real.coe_toNNReal _ hmean]
  have hS (z i) : (S z i : ℝ) = exitPrefixSum (fun j => ((V z j).2.1 : ℝ)) i := by
    simp only [S,exitPrefixSum,NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> rfl
  have HC := hclock hp hQ b k hb hk hN (V := V) hrec p h₂ hlog hup
  have bound : M {z | ∃ i ≤ k, S z i ∉ Icc (u i-H) (u i+H)} ≤ .ofReal (Real.exp (-p)) := by
    apply (measure_mono ?_).trans HC
    rintro z ⟨i,hi,ht⟩
    have hg : (H : ℝ) < ‖(S z i : ℝ)-(u i : ℝ)‖ := by
      by_contra! hbad
      rw [Real.norm_eq_abs,abs_le] at hbad
      apply ht
      constructor
      · apply tsub_le_iff_right.mpr
        change (u i : ℝ) ≤ (S z i : ℝ)+H
        linarith only [hbad.1]
      · change (S z i : ℝ) ≤ (u i : ℝ)+H
        linarith only [hbad.2]
    rw [hS,hu] at hg
    change Real.exp 1*K < clockDeviation (fun j => ((V z j).2.1 : ℝ)) mean
    exact (lt_of_le_of_lt hH hg).trans_le (Finset.le_sup'
      (fun j => ‖exitPrefixSum (fun l => ((V z l).2.1 : ℝ)) j-(j : ℝ)*mean‖)
      (Finset.mem_range.mpr (by omega : i < k+1)))
  let : IsProbabilityMeasure Q := hQ.gaussian.isProbabilityMeasure
  have mX : Measurable (fun w : Path d => a⁻¹ • w b) :=
    (measurable_pi_apply (X := fun _ : ℕ => Space d) b).const_smul a⁻¹
  let : IsProbabilityMeasure walk := hp.greedyLaw_isProbabilityMeasure _
  let : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map mX.aemeasurable
  have hpath := (measurePreserving_snd (μ := Measure.pi (fun _ : Fin k => ξ)) (ν := Q)).comp_hasLaw hpair
  have h := brownian_grid_clock_comparison hQ hd hpath (Nat.mul_pos hb hk)
    (Nat.le_mul_of_pos_left k hb) u S hHpos h₂ hlog bound
  rw [two_mul]
  apply (measure_mono_ae ?_).trans h
  filter_upwards [hprefix] with z hz
  rintro ⟨i,hi,s,hs,hs'⟩
  refine ⟨i,hi,s,hs,?_⟩
  change _ < ‖(Real.sqrt d)⁻¹ • (z.2.2 (S z i)-z.2.2 s)‖
  rw [smul_sub,← show exitPrefixSum (X z.1) i = (Real.sqrt d)⁻¹ • z.2.2 (S z i) from hz.2 i]
  exact hs'

end Capacity.Paper62
