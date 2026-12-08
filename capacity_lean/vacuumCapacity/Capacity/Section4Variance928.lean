import Capacity.BrownianFromConcatenation
import Capacity.Subsection31Jump928

/-!
# The variance comparison in Once, Section 4.1

The ORRW proof of approximate additivity uses its deterministic unit-step
bound on the exceptional coupling event. A Poisson cleaner has unbounded
jumps. These lemmas isolate the exact replacement: a second-moment cost on
that event. They apply to the actual endpoint pair on a coupling space, with
no bounded-increment assumption.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace Capacity.Draft928

/-- The range event used to control moments on a coupling failure. -/
def rangeEvent {d : ℕ} (N : ℕ) (a : ℝ) : Set (Path d) :=
  {W | ∃ n ≤ N, (N : ℝ) * a < dist (W n) (W 0)}

theorem range_le_of_no_large_jump {d : ℕ} (W : Path d)
    (N : ℕ) {a : ℝ} (hnot : W ∉ jumpEvent N a) :
    ∀ n ≤ N, dist (W n) (W 0) ≤ (n : ℝ) * a := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
      have hnN : n < N := by omega
      have hj : dist (W n) (W (n + 1)) ≤ a := by
        by_contra h
        exact hnot ⟨n, hnN, lt_of_not_ge h⟩
      have htri := dist_triangle (W (n + 1)) (W n) (W 0)
      rw [dist_comm (W (n + 1)) (W n)] at htri
      have hp := ih (by omega)
      push_cast
      nlinarith

theorem rangeEvent_subset_jumpEvent {d : ℕ} (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    rangeEvent (d := d) N a ⊆ jumpEvent N a := by
  intro W ⟨n, hn, hfar⟩
  by_contra hnot
  have hbound := range_le_of_no_large_jump W N hnot n hn
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right hnR ha]

/-- An unconditional range tail for the original Poisson cleaner. This is
the input from which polynomial endpoint moments can be obtained by tail
integration. The factor `2^N` matters when choosing a truncation radius. -/
theorem UnitPoissonCountLaw.poisson_range_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start : Space d) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    poissonGreedyLaw μ config start (rangeEvent N a) ≤
      ENNReal.ofReal ((2 : ℝ) ^ N *
        Real.exp (-(unitBallCoefficient d * a ^ d) / 2)) := by
  exact (measure_mono (rangeEvent_subset_jumpEvent N ha.le)).trans
    (poisson_jump_bound hProcess hc hd start N ha)

/-- The far-center part of the Section 4.4 transition argument uses a
Poisson range tail, since the cleaner has no deterministic speed limit. -/
theorem UnitPoissonCountLaw.far_endpoint_ball_bound
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config)
    (hd : 0 < d) (start center : Space d) (N : ℕ) {a r : ℝ}
    (ha : 0 < a) (hfar : (N : ℝ) * a + r < dist center start) :
    poissonGreedyLaw μ config start
      {W | W N ∈ Metric.ball center r} ≤
        ENNReal.ofReal ((2 : ℝ) ^ N *
          Real.exp (-(unitBallCoefficient d * a ^ d) / 2)) := by
  have hsub : ∀ᵐ W ∂poissonGreedyLaw μ config start,
      W ∈ {W | W N ∈ Metric.ball center r} → W ∈ rangeEvent N a := by
    filter_upwards [hProcess.greedyLaw_starts_ae start] with W hstart
    intro hball
    have hr : dist (W N) center < r := Metric.mem_ball.mp hball
    have htri := dist_triangle center (W N) start
    rw [dist_comm center (W N)] at htri
    refine ⟨N, le_rfl, ?_⟩
    rw [hstart]
    linarith
  exact (measure_mono_ae hsub).trans
    (poisson_range_bound hProcess hc hd start N ha)

/-- The good-event calculation in Once, Lemma 4.2, before integration. -/
theorem square_difference_le_of_close {x y δ : ℝ} (hδ : |x - y| ≤ δ) :
    |x ^ 2 - y ^ 2| ≤ δ * (2 * |y| + δ) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have hsum : |x + y| ≤ |x - y| + 2 * |y| := by
    calc
      |x + y| = |(x - y) + (y + y)| := by congr 1; ring
      _ ≤ |x - y| + |y + y| := abs_add_le _ _
      _ ≤ |x - y| + 2 * |y| := by
        rw [show y + y = (2 : ℝ) * y by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul]
  calc
    |x - y| * |x + y| ≤ |x - y| * (|x - y| + 2 * |y|) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ ≤ δ * (δ + 2 * |y|) := by gcongr
    _ = _ := by ring

/-- The elementary cost of a coupling failure. -/
theorem square_difference_le_sum (x y : ℝ) :
    |x ^ 2 - y ^ 2| ≤ x ^ 2 + y ^ 2 := by
  rcases le_total (x ^ 2) (y ^ 2) with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg x]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg y]

/-- A pointwise form of the cleaner's approximate-additivity calculation.
The `bad` term must be integrated and bounded using a jump or range moment
estimate; a small failure probability alone is not enough. -/
theorem square_difference_le_good_bad
    {x y δ : ℝ} (hδ : 0 ≤ δ) (good : Prop) [Decidable good]
    (hgood : good → |x - y| ≤ δ) :
    |x ^ 2 - y ^ 2| ≤
      δ * (2 * |y| + δ) + if good then 0 else x ^ 2 + y ^ 2 := by
  split_ifs with hg
  · simpa using square_difference_le_of_close (hgood hg)
  · have h := square_difference_le_sum x y
    nlinarith [mul_nonneg hδ (by positivity : 0 ≤ 2 * |y| + δ)]

/-- Quantitative second-moment comparison for two endpoints on a common
probability space. The last integral is the cost of the coupling failure.
It cannot be replaced by the failure probability for the cleaner. -/
theorem coupled_second_moment_difference
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hX : Integrable (fun ω => X ω ^ 2) μ)
    (hY : Integrable (fun ω => Y ω ^ 2) μ)
    (hYabs : Integrable (fun ω => |Y ω|) μ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ ω ∈ G, |X ω - Y ω| ≤ δ) :
    |(∫ ω, X ω ^ 2 ∂μ) - (∫ ω, Y ω ^ 2 ∂μ)| ≤
      δ * (2 * (∫ ω, |Y ω| ∂μ) + δ) +
        ∫ ω, Gᶜ.indicator (fun ω => X ω ^ 2 + Y ω ^ 2) ω ∂μ := by
  let f : Ω → ℝ := fun ω => X ω ^ 2 - Y ω ^ 2
  let b : Ω → ℝ := fun ω => Gᶜ.indicator (fun ω => X ω ^ 2 + Y ω ^ 2) ω
  have hf : Integrable f μ := hX.sub hY
  have hb : Integrable b μ := (hX.add hY).indicator hG.compl
  have hs : Integrable (fun ω => 2 * |Y ω| + δ) μ :=
    (hYabs.const_mul 2).add (integrable_const δ)
  have ht : Integrable (fun ω => δ * (2 * |Y ω| + δ)) μ := hs.const_mul δ
  have hr : Integrable (fun ω => δ * (2 * |Y ω| + δ) + b ω) μ := by
    exact ht.add hb
  have hp (ω : Ω) : |f ω| ≤ δ * (2 * |Y ω| + δ) + b ω := by
    dsimp [f, b]
    by_cases hg : ω ∈ G
    · simpa [hg] using square_difference_le_of_close (hclose ω hg)
    · simpa [hg] using
        square_difference_le_good_bad hδ (ω ∈ G) (fun h => hclose ω h)
  calc
    _ = |∫ ω, f ω ∂μ| := by rw [integral_sub hX hY]
    _ ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, δ * (2 * |Y ω| + δ) + b ω ∂μ :=
      integral_mono hf.abs hr hp
    _ = _ := by
      rw [integral_add ht hb, integral_const_mul, integral_add
        (hYabs.const_mul 2) (integrable_const δ), integral_const_mul]
      simp only [integral_const, smul_eq_mul]
      simp only [probReal_univ]
      ring

/-- A fourth-moment substitute for the unit-step exceptional-event bound
in Once.  Choosing `η` on the scale of the square root of the failure
probability gives the usual Cauchy--Schwarz order. -/
theorem bad_event_moment_cost
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hZ : Integrable Z μ) (hZsq : Integrable (fun ω => Z ω ^ 2) μ)
    {η : ℝ} (hη : 0 < η) :
    (∫ ω, Gᶜ.indicator Z ω ∂μ) ≤
      η * (∫ ω, Z ω ^ 2 ∂μ) + μ.real Gᶜ / (4 * η) := by
  have hleft : Integrable (Gᶜ.indicator Z) μ := hZ.indicator hG.compl
  have hconst : Integrable (Gᶜ.indicator (fun _ => (4 * η)⁻¹)) μ :=
    (integrable_const _).indicator hG.compl
  have hright : Integrable
      (fun ω => η * Z ω ^ 2 + Gᶜ.indicator (fun _ => (4 * η)⁻¹) ω) μ :=
    (hZsq.const_mul η).add hconst
  have hpoint (ω : Ω) :
      Gᶜ.indicator Z ω ≤
        η * Z ω ^ 2 + Gᶜ.indicator (fun _ => (4 * η)⁻¹) ω := by
    by_cases hω : ω ∈ Gᶜ
    · simp only [Set.indicator_of_mem hω]
      have hη4 : 0 < 4 * η := by positivity
      have hsq := sq_nonneg (2 * η * Z ω - 1)
      have heq : (4 * η)⁻¹ * (4 * η) = 1 := inv_mul_cancel₀ hη4.ne'
      nlinarith [mul_nonneg (sq_nonneg (Z ω)) hη.le]
    · simp [hω]
      positivity
  calc
    _ ≤ ∫ ω, η * Z ω ^ 2 + Gᶜ.indicator (fun _ => (4 * η)⁻¹) ω ∂μ :=
      integral_mono hleft hright hpoint
    _ = _ := by
      rw [integral_add (hZsq.const_mul η) hconst,
        integral_const_mul, integral_indicator_const _ hG.compl, smul_eq_mul]
      ring

/-- The exceptional-event term for a pair of coupled endpoints, expressed
directly in terms of their fourth moments. This is the precise replacement
for the deterministic unit-step bound used in Once, Lemma 4.2. -/
theorem bad_event_pair_square_cost
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ)
    (hY2 : Integrable (fun ω => Y ω ^ 2) μ)
    (hX4 : Integrable (fun ω => X ω ^ 4) μ)
    (hY4 : Integrable (fun ω => Y ω ^ 4) μ)
    {MX MY η : ℝ} (hη : 0 < η)
    (hMX : (∫ ω, X ω ^ 4 ∂μ) ≤ MX)
    (hMY : (∫ ω, Y ω ^ 4 ∂μ) ≤ MY) :
    (∫ ω, Gᶜ.indicator (fun ω => X ω ^ 2 + Y ω ^ 2) ω ∂μ) ≤
      2 * η * (MX + MY) + μ.real Gᶜ / (4 * η) := by
  let Z : Ω → ℝ := fun ω => X ω ^ 2 + Y ω ^ 2
  have hZ : Integrable Z μ := hX2.add hY2
  have hmaj : Integrable (fun ω => 2 * (X ω ^ 4 + Y ω ^ 4)) μ :=
    (hX4.add hY4).const_mul 2
  have hpoint (ω : Ω) :
      (X ω ^ 2 + Y ω ^ 2) ^ 2 ≤ 2 * (X ω ^ 4 + Y ω ^ 4) := by
    nlinarith [sq_nonneg (X ω ^ 2 - Y ω ^ 2)]
  have hZsq : Integrable (fun ω => Z ω ^ 2) μ := by
    apply hmaj.mono' (hZ.aestronglyMeasurable.pow 2)
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint ω
  have hfourth :
      (∫ ω, Z ω ^ 2 ∂μ) ≤ 2 * (MX + MY) := by
    calc
      (∫ ω, Z ω ^ 2 ∂μ) ≤
          ∫ ω, 2 * (X ω ^ 4 + Y ω ^ 4) ∂μ :=
        integral_mono hZsq hmaj (fun ω => hpoint ω)
      _ = 2 * ((∫ ω, X ω ^ 4 ∂μ) + (∫ ω, Y ω ^ 4 ∂μ)) := by
        rw [integral_const_mul, integral_add hX4 hY4]
      _ ≤ 2 * (MX + MY) := by linarith
  have hbad := bad_event_moment_cost μ Z G hG hZ hZsq hη
  dsimp [Z] at hbad
  linarith [mul_le_mul_of_nonneg_left hfourth hη.le]

/-- Once, Lemma 4.2, with the Poisson cleaner's unbounded-jump cost kept
explicit. Here `vIndependent = vShort + vLong` is the independent-block
identity, to be supplied by the chosen block coupling. -/
theorem approximate_additivity_of_endpoint_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hX : Integrable (fun ω => X ω ^ 2) μ)
    (hY : Integrable (fun ω => Y ω ^ 2) μ)
    (hYabs : Integrable (fun ω => |Y ω|) μ)
    {δ M B vShort vLong vCombined : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ ω ∈ G, |X ω - Y ω| ≤ δ)
    (hactual : (∫ ω, X ω ^ 2 ∂μ) = vCombined)
    (hindependent : (∫ ω, Y ω ^ 2 ∂μ) = vShort + vLong)
    (hfirst : (∫ ω, |Y ω| ∂μ) ≤ M)
    (hbad : (∫ ω, Gᶜ.indicator (fun ω => X ω ^ 2 + Y ω ^ 2) ω ∂μ) ≤ B) :
    |vCombined - vShort - vLong| ≤ δ * (2 * M + δ) + B := by
  have h := coupled_second_moment_difference μ X Y G hG hX hY hYabs hδ hclose
  rw [hactual, hindependent] at h
  have hM : δ * (2 * (∫ ω, |Y ω| ∂μ) + δ) ≤ δ * (2 * M + δ) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hδ
  have heq : vCombined - vShort - vLong = vCombined - (vShort + vLong) := by ring
  rw [heq]
  linarith

/-- The dyadic step in Once, Corollary 4.4. The power-law estimate for
the additivity error can be substituted for `error` later. -/
theorem dyadic_variance_ratio_difference
    (v : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {error : ℝ}
    (hadd : |v (2 * n) - 2 * v n| ≤ error) :
    |v (2 * n) / (2 * n : ℝ) - v n / n| ≤ error / (2 * n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htwo : (0 : ℝ) < 2 * n := by positivity
  have heq : v (2 * n) / (2 * n : ℝ) - v n / n =
      (v (2 * n) - 2 * v n) / (2 * n : ℝ) := by
    field_simp
  rw [heq, abs_div, abs_of_pos htwo]
  exact div_le_div_of_nonneg_right hadd htwo.le

/-- Repeated approximate additivity, the `t = q s + r` calculation in
Once, Corollary 4.3. A uniform error at each addition grows at most
linearly with the number of copies. -/
theorem almost_additive_multiple
    (v : ℕ → ℝ) (N s q : ℕ) {E : ℝ} (hv0 : v 0 = 0)
    (hadd : ∀ a b : ℕ, a + b ≤ N → |v (a + b) - v a - v b| ≤ E)
    (hqs : q * s ≤ N) :
    |v (q * s) - (q : ℝ) * v s| ≤ (q : ℝ) * E := by
  induction q with
  | zero => simp [hv0]
  | succ q ih =>
      have hq : q * s ≤ N :=
        (Nat.mul_le_mul_right s (Nat.le_succ q)).trans hqs
      have hstep := hadd (q * s) s (by simpa [Nat.succ_mul] using hqs)
      have hrec := ih hq
      calc
        |v ((q + 1) * s) - ((q + 1 : ℕ) : ℝ) * v s| =
            |(v (q * s + s) - v (q * s) - v s) +
              (v (q * s) - (q : ℝ) * v s)| := by
                congr 1
                push_cast
                ring_nf
        _ ≤ |v (q * s + s) - v (q * s) - v s| +
              |v (q * s) - (q : ℝ) * v s| := abs_add_le _ _
        _ ≤ E + (q : ℝ) * E := add_le_add hstep hrec
        _ = ((q + 1 : ℕ) : ℝ) * E := by push_cast; ring

/-- Telescoping the adjacent-scale rate errors, as in Once,
Corollary 4.4. This statement leaves the scale-specific errors explicit. -/
theorem dyadic_variance_ratio_telescope
    (v : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (error : ℕ → ℝ) (k : ℕ)
    (hadd : ∀ j < k,
      |v (2 ^ (j + 1) * n) - 2 * v (2 ^ j * n)| ≤ error j) :
    |v (2 ^ k * n) / (2 ^ k * n : ℝ) - v n / n| ≤
      ∑ j ∈ Finset.range k, error j / (2 ^ (j + 1) * n : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev : ∀ j < k,
          |v (2 ^ (j + 1) * n) - 2 * v (2 ^ j * n)| ≤ error j :=
        fun j hj => hadd j (by omega)
      have hi := ih hprev
      have hn' : 0 < 2 ^ k * n := Nat.mul_pos (pow_pos (by omega) _) hn
      have hk : |v (2 * (2 ^ k * n)) - 2 * v (2 ^ k * n)| ≤ error k := by
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hadd k (by omega)
      have hs := dyadic_variance_ratio_difference v hn' hk
      have hs' :
          |v (2 ^ (k + 1) * n) / (2 ^ (k + 1) * n : ℝ) -
            v (2 ^ k * n) / (2 ^ k * n : ℝ)| ≤
          error k / (2 ^ (k + 1) * n : ℝ) := by
        simpa [pow_succ, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using hs
      have htri := abs_sub_le
        (v (2 ^ (k + 1) * n) / (2 ^ (k + 1) * n : ℝ))
        (v (2 ^ k * n) / (2 ^ k * n : ℝ))
        (v n / n)
      simpa only [Finset.sum_range_succ, add_comm] using
        (htri.trans (add_le_add hs' hi))

end Capacity.Draft928
