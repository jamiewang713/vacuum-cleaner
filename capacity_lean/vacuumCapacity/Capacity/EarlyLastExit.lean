import Capacity.AdaptivePoissonJump
import Capacity.LastExit
import Capacity.GreedyPathLaw

/-! Early lower last-exit and annular-placement estimates for the actual Poisson walk.
The probability of a heavy tested ball is retained explicitly. No H2 probability input,
transience, or stopping-time property of a last exit is assumed. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Capacity

theorem early_step_budget {L a : ℝ} (hL : 0 < L) (ha : a ≤ L / 2) :
    (⌊L ^ (1 / 3 : ℝ)⌋₊ : ℝ) * (L ^ (2 / 3 : ℝ) / 8) ≤ L - a := by
  have hfloor : (⌊L ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  have hmul : L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  calc
    _ ≤ L ^ (1 / 3 : ℝ) * (L ^ (2 / 3 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right hfloor (by positivity)
    _ = L / 8 := by rw [← mul_div_assoc, hmul]
    _ ≤ L - a := by linarith

theorem dist_path_le_steps_mul {X : Type*} [PseudoMetricSpace X]
    (W : ℕ → X) (n : ℕ) (b : ℝ)
    (hstep : ∀ k < n, dist (W k) (W (k + 1)) ≤ b) :
    dist (W 0) (W n) ≤ (n : ℝ) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hprev := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
      have hnext := hstep n (Nat.lt_succ_self n)
      have htri := dist_triangle (W 0) (W n) (W (n + 1))
      push_cast
      nlinarith

theorem mem_cthickening_of_short_steps {d : ℕ} (W : Path d) (A : Set (Space d))
    {K : ℕ} {b c : ℝ} (hstart : W 0 ∈ A) (hscale : (K : ℝ) * b ≤ c)
    (hstep : ∀ k < K, dist (W k) (W (k + 1)) ≤ b) :
    W K ∈ cthickening c A := by
  apply mem_cthickening_of_dist_le (W K) (W 0) c A hstart
  rw [dist_comm]
  exact (dist_path_le_steps_mul W K b hstep).trans hscale

theorem lastExitWithin_gt_of_short_steps {d : ℕ} (W : Path d) (A : Set (Space d))
    {K H : ℕ} {b c : ℝ} (hstart : W 0 ∈ A) (hKH : K ≤ H)
    (hscale : (K : ℝ) * b ≤ c)
    (hstep : ∀ k < K, dist (W k) (W (k + 1)) ≤ b) :
    K < lastExitWithin W (cthickening c A) H :=
  visit_lt_lastExitWithin hKH (mem_cthickening_of_short_steps W A hstart hscale hstep)

theorem lastExitWithin_le_imp_long_step {d : ℕ} (W : Path d) (A : Set (Space d))
    {K H : ℕ} {b c : ℝ} (hstart : W 0 ∈ A) (hKH : K ≤ H)
    (hscale : (K : ℝ) * b ≤ c)
    (hearly : lastExitWithin W (cthickening c A) H ≤ K) :
    ∃ k < K, b < dist (W k) (W (k + 1)) := by
  by_contra h
  push Not at h
  exact (not_lt_of_ge hearly) (lastExitWithin_gt_of_short_steps W A hstart hKH hscale h)

theorem mem_larger_cthickening_of_short_step {d : ℕ} {A : Set (Space d)}
    {u v : Space d} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : u ∈ cthickening c A) (hstep : dist u v ≤ a) :
    v ∈ cthickening (a + c) A := by
  apply cthickening_cthickening_subset ha hc A
  exact mem_cthickening_of_dist_le v u a (cthickening c A) hu (by simpa [dist_comm] using hstep)

theorem lastExitWithin_mem_annulus_of_short_step {d : ℕ}
    (W : Path d) (A : Set (Space d)) (H : ℕ) {a L : ℝ}
    (ha : 0 ≤ a) (haL : a ≤ L) (hstart : W 0 ∈ A)
    (hH : lastExitWithin W (cthickening (L - a) A) H ≤ H)
    (hstep : dist (W (lastExitWithin W (cthickening (L - a) A) H - 1))
      (W (lastExitWithin W (cthickening (L - a) A) H)) ≤ a) :
    W (lastExitWithin W (cthickening (L - a) A) H) ∈
      cthickening L A \ cthickening (L - a) A := by
  have hprev := lastExitWithin_predecessor_mem (H := H)
    (self_subset_cthickening A hstart : W 0 ∈ cthickening (L - a) A)
  refine ⟨?_, no_return_after_lastExitWithin le_rfl hH⟩
  have hmem := mem_larger_cthickening_of_short_step ha (sub_nonneg.mpr haL) hprev hstep
  simpa only [show a + (L - a) = L by ring] using hmem

theorem lastExitWithin_not_annular_imp_long_step {d : ℕ}
    (W : Path d) (A : Set (Space d)) {N H : ℕ} {a L : ℝ}
    (ha : 0 ≤ a) (haL : a ≤ L) (hstart : W 0 ∈ A) (hNH : N ≤ H)
    (hN : lastExitWithin W (cthickening (L - a) A) H ≤ N)
    (hbad : W (lastExitWithin W (cthickening (L - a) A) H) ∉
      cthickening L A \ cthickening (L - a) A) :
    ∃ k < N, a < dist (W k) (W (k + 1)) := by
  let θ := lastExitWithin W (cthickening (L - a) A) H
  have hpos : 0 < θ := lastExitWithin_pos _ _ _
  have hlong : a < dist (W (θ - 1)) (W θ) := by
    by_contra h
    exact hbad (lastExitWithin_mem_annulus_of_short_step W A H ha haL hstart
      (hN.trans hNH) (le_of_not_gt h))
  refine ⟨θ - 1, by omega, ?_⟩
  simpa only [Nat.sub_add_cancel hpos] using hlong

theorem Parameters.annularUsable_of_mem_annulus {d : ℕ} (p : Parameters d)
    {A : Set (Space d)} {z : Space d} {k : GridIndex d}
    (ha : p.a ≤ p.L / d) (hcell : z ∈ p.cell k)
    (hlocal : z ∈ ball p.x (2 * p.r))
    (hann : z ∈ cthickening p.L A \ p.obstacle A) : p.annularUsable A k := by
  have hscale : (1 - 1 / (d : ℝ)) * p.L ≤ p.L - p.a := by
    calc
      _ = p.L - p.L / d := by ring
      _ ≤ p.L - p.a := sub_le_sub_left ha _
  have hfar : ENNReal.ofReal (p.L - p.a) < infEDist z A := lt_of_not_ge hann.2
  exact ⟨⟨z, hcell, (ENNReal.ofReal_le_ofReal hscale).trans hfar.le, hann.1⟩,
    ⟨z, hcell, hlocal⟩⟩

def earlyHeavyEvent {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (start : Space d) (N : ℕ) (ρ : ℝ) : Set Ω :=
  {ω | ∃ n < N, HeavyIn (inductionHeavyThreshold d)
    (sweptHistory (config ω).1 start n) (greedyPath (config ω).1 start n) ρ}

theorem long_step_before_subset_heavy_or_nonheavy {d : ℕ} {Ω : Type*}
    (config : Ω → Configuration d) (start : Space d) (N : ℕ) (ρ : ℝ) :
    {ω | ∃ n < N, ρ < dist (greedyPath (config ω).1 start n)
      (greedyPath (config ω).1 start (n + 1))} ⊆
      earlyHeavyEvent config start N ρ ∪
        ⋃ n ∈ Finset.range N, adaptiveNonheavyLongJump config start n ρ := by
  rintro ω ⟨n, hn, hjump⟩
  by_cases hh : HeavyIn (inductionHeavyThreshold d) (sweptHistory (config ω).1 start n)
      (greedyPath (config ω).1 start n) ρ
  · exact Or.inl ⟨n, hn, hh⟩
  · exact Or.inr (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hh, hjump.le⟩)

theorem UnitPoissonCountLaw.long_step_before_bound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (N : ℕ) {ρ : ℝ} (hρ : inductionMinRadius d ≤ ρ) :
    μ {ω | ∃ n < N, ρ < dist (greedyPath (config ω).1 start n)
      (greedyPath (config ω).1 start (n + 1))} ≤
      μ (earlyHeavyEvent config start N ρ) +
        (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) ρ)).toReal / 2)) := by
  refine (measure_mono (long_step_before_subset_heavy_or_nonheavy config start N ρ)).trans ?_
  exact (measure_union_le _ _).trans (add_le_add le_rfl
    (hProcess.adaptive_nonheavy_jump_before_bound hd start N hρ))

theorem UnitPoissonCountLaw.early_lastExit_lower_tail {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (A : Set (Space d)) {K H : ℕ} {b c : ℝ}
    (hstart : start ∈ A) (hKH : K ≤ H) (hscale : (K : ℝ) * b ≤ c)
    (hb : inductionMinRadius d ≤ b) :
    μ {ω | lastExitWithin (greedyPath (config ω).1 start) (cthickening c A) H ≤ K} ≤
      μ (earlyHeavyEvent config start K b) +
        (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) b)).toReal / 2)) := by
  refine (measure_mono ?_).trans (hProcess.long_step_before_bound hd start K hb)
  intro ω hω
  exact lastExitWithin_le_imp_long_step _ A (by simpa using hstart) hKH hscale hω

theorem UnitPoissonCountLaw.early_lastExit_annular_failure {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (A : Set (Space d)) {N H : ℕ} {a L : ℝ}
    (hstart : start ∈ A) (hNH : N ≤ H) (ha : inductionMinRadius d ≤ a) (haL : a ≤ L) :
    μ {ω | lastExitWithin (greedyPath (config ω).1 start) (cthickening (L - a) A) H ≤ N ∧
      greedyPath (config ω).1 start
        (lastExitWithin (greedyPath (config ω).1 start) (cthickening (L - a) A) H) ∉
          cthickening L A \ cthickening (L - a) A} ≤
      μ (earlyHeavyEvent config start N a) +
        (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) a)).toReal / 2)) := by
  have ha0 : 0 ≤ a := (show 0 ≤ inductionMinRadius d by
    unfold inductionMinRadius; positivity).trans ha
  refine (measure_mono ?_).trans (hProcess.long_step_before_bound hd start N ha)
  rintro ω ⟨hN, hbad⟩
  exact lastExitWithin_not_annular_imp_long_step _ A ha0 haL (by simpa using hstart) hNH hN hbad

/-- The manuscript's real lower-time threshold, with the tested-radius condition explicit. -/
theorem UnitPoissonCountLaw.early_lastExit_lower_tail_scale {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    (start : Space d) (A : Set (Space d)) {H : ℕ} {a L : ℝ}
    (hstart : start ∈ A) (hL : 0 < L) (ha : a ≤ L / 2)
    (hH : ⌊L ^ (1 / 3 : ℝ)⌋₊ ≤ H)
    (hb : inductionMinRadius d ≤ L ^ (2 / 3 : ℝ) / 8) :
    μ {ω | (lastExitWithin (greedyPath (config ω).1 start) (cthickening (L - a) A) H : ℝ) <
      L ^ (1 / 3 : ℝ)} ≤
      μ (earlyHeavyEvent config start ⌊L ^ (1 / 3 : ℝ)⌋₊ (L ^ (2 / 3 : ℝ) / 8)) +
        (⌊L ^ (1 / 3 : ℝ)⌋₊ : ℝ≥0∞) * ENNReal.ofReal
          (Real.exp (-(volume (ball (0 : Space d) (L ^ (2 / 3 : ℝ) / 8))).toReal / 2)) := by
  refine (measure_mono ?_).trans
    (hProcess.early_lastExit_lower_tail hd start A hstart hH (early_step_budget hL ha) hb)
  exact fun _ hω => Nat.le_floor hω.le

/-- The two early jump bounds and the H1 upper tail apply to the same actual path.
The two heavy-event probabilities remain explicit; no H2 estimate is inserted here. -/
theorem UnitPoissonCountLaw.lastExit_placement_failure {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (p : Parameters d) (hp : p.AdmissibleScales)
    {C : ℝ} (hH1 : H1 (poissonGreedyLaw μ config) p.T C)
    (start : Space d) (A : Set (Space d)) (hstart : start ∈ A)
    (hA : A ⊆ p.enlargedBall)
    (hn : ¬ HeavyIn (inductionHeavyThreshold d) A p.x (4 * p.r))
    {K H : ℕ} {b : ℝ} (hKH : K ≤ H) (hNH : ⌊p.r ^ 2 / 2⌋₊ ≤ H) (hH : (H : ℝ) < p.T)
    (hbudget : (K : ℝ) * b ≤ p.L - p.a) (hb : inductionMinRadius d ≤ b)
    (ha : inductionMinRadius d ≤ p.a) (haL : p.a ≤ p.L) :
    μ {ω | ¬ (K < lastExitWithin (greedyPath (config ω).1 start) (p.obstacle A) H ∧
      lastExitWithin (greedyPath (config ω).1 start) (p.obstacle A) H ≤ ⌊p.r ^ 2 / 2⌋₊ ∧
      greedyPath (config ω).1 start
        (lastExitWithin (greedyPath (config ω).1 start) (p.obstacle A) H) ∈
          cthickening p.L A \ p.obstacle A)} ≤
      (μ (earlyHeavyEvent config start K b) +
        (K : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) b)).toReal / 2))) +
      ENNReal.ofReal C * ENNReal.ofReal
        (bufferedAvoidanceConstant d * p.r ^ bufferedAvoidanceExponent d) +
      (μ (earlyHeavyEvent config start ⌊p.r ^ 2 / 2⌋₊ p.a) +
        (⌊p.r ^ 2 / 2⌋₊ : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-(volume (ball (0 : Space d) p.a)).toReal / 2))) := by
  let W := fun ω => greedyPath (config ω).1 start
  let θ := fun ω => lastExitWithin (W ω) (p.obstacle A) H
  let lowerBad : Set Ω := {ω | θ ω ≤ K}
  let upperBad : Set Ω := {ω | ⌊p.r ^ 2 / 2⌋₊ < θ ω}
  let annularBad : Set Ω := {ω | θ ω ≤ ⌊p.r ^ 2 / 2⌋₊ ∧
    W ω (θ ω) ∉ cthickening p.L A \ p.obstacle A}
  have hsub : {ω | ¬ (K < θ ω ∧ θ ω ≤ ⌊p.r ^ 2 / 2⌋₊ ∧
      W ω (θ ω) ∈ cthickening p.L A \ p.obstacle A)} ⊆
      (lowerBad ∪ upperBad) ∪ annularBad := by
    intro ω hω
    by_cases hk : K < θ ω
    · by_cases hn' : θ ω ≤ ⌊p.r ^ 2 / 2⌋₊
      · exact Or.inr ⟨hn', fun hann => hω ⟨hk, hn', hann⟩⟩
      · exact Or.inl (Or.inr (lt_of_not_ge hn'))
    · exact Or.inl (Or.inl (le_of_not_gt hk))
  have hd : 0 < d := lt_trans (by decide : 0 < 3) hp.1
  have ha0 : 0 ≤ p.a := (show 0 ≤ inductionMinRadius d by
    unfold inductionMinRadius; positivity).trans ha
  have hlow := hProcess.early_lastExit_lower_tail hd start A hstart hKH hbudget hb
  have hupp := hProcess.nonheavy_lastExit_upper_tail p hp hH1 start hA hn (p.obstacle A)
    isClosed_cthickening.measurableSet (cthickening_mono (by linarith : p.L - p.a ≤ p.L) A) hH
  have hann := hProcess.early_lastExit_annular_failure hd start A hstart hNH ha haL
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans
      (add_le_add (add_le_add hlow hupp) hann)))

end Capacity
