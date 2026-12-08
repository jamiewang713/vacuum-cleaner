import Capacity.BlockEndpointApproximation
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Deterministic profile bookkeeping for Once, Lemma 4.7.

All times and all block errors concern one fixed collection of paths. The
last block is capped at the horizon, while its error allowance is evaluated
at its nominal scale. The final finite union charges each block failure once.
No Brownian construction or cleaner induction hypothesis is asserted here.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace Capacity.Draft928

def geometricProfileStart928 (a i : ℕ) : ℕ := (2 ^ i - 1) * a

def geometricProfileCut928 (a T i : ℕ) : ℕ := min (geometricProfileStart928 a i) T

def geometricProfileNominal928 (a T i : ℕ) : ℕ := min (2 ^ i * a) T

theorem geometricProfileStart928_succ (a i : ℕ) :
    geometricProfileStart928 a (i + 1) = geometricProfileStart928 a i + 2 ^ i * a := by
  have hp : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
  unfold geometricProfileStart928
  rw [pow_succ]
  rw [show 2 ^ i * 2 - 1 = (2 ^ i - 1) + 2 ^ i by omega, Nat.add_mul]

theorem geometricProfileCut928_monotone (a T : ℕ) :
    Monotone (geometricProfileCut928 a T) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold geometricProfileCut928
  rw [geometricProfileStart928_succ]
  exact min_le_min_right T (Nat.le_add_right _ _)

/-- The last remainder is at most its nominal scale, which remains
between the base scale and the horizon even if the remainder is one. -/
theorem geometricProfileNominal928_bounds {a T : ℕ} (haT : a ≤ T) (i : ℕ) :
    a ≤ geometricProfileNominal928 a T i ∧
      geometricProfileNominal928 a T i ≤ T ∧
      noiseWindowLength (geometricProfileCut928 a T) i ≤ geometricProfileNominal928 a T i := by
  have hp : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
  have hbase : a ≤ 2 ^ i * a := by nlinarith
  refine ⟨le_min hbase haT, min_le_right _ _, ?_⟩
  unfold noiseWindowLength geometricProfileCut928 geometricProfileNominal928
  rw [geometricProfileStart928_succ]
  omega

/-- Choose a genuinely active block, avoiding flat cuts after the capped
horizon. Strictness at its left endpoint is needed for the scale bound. -/
theorem exists_strict_active_block928 {cut : ℕ → ℕ} (hzero : cut 0 = 0)
    {K s : ℕ} (hs : 0 < s) (hsK : s ≤ cut K) :
    ∃ i < K, cut i < s ∧ s ≤ cut (i + 1) := by
  induction K with
  | zero => omega
  | succ K ih =>
      by_cases h : cut K < s
      · exact ⟨K, by omega, h, hsK⟩
      · obtain ⟨i, hi, hleft, hright⟩ := ih (by omega)
        exact ⟨i, by omega, hleft, hright⟩

/-- At a time in block `i`, later zero-start blocks make no contribution.
This is the prefix form of the existing total block-error estimate. -/
theorem blockJoin_error_through_active928 {d : ℕ} {start : Space d}
    {W : Path d} {B : ℕ → Path d} {cut : ℕ → ℕ}
    (hcut : Monotone cut) (hzero : cut 0 = 0) (hW : W 0 = start)
    (hB : ∀ j, B j 0 = 0) {K i s : ℕ} (hi : i < K)
    (hleft : cut i ≤ s) (hright : s ≤ cut (i + 1))
    (δ : ℕ → ℝ) (hδ : ∀ j < K, 0 ≤ δ j)
    (hclose : ∀ j < K, ∀ u ≤ noiseWindowLength cut j,
      dist (W (cut j + u)) (W (cut j) + B j u) ≤ δ j) :
    dist (W s) (blockJoin start cut B K s) ≤ ∑ j ∈ Finset.range (i + 1), δ j := by
  have hfull := blockJoin_eq_partial_sum start hcut hB hi hleft hright
  have hprefix := blockJoin_eq_partial_sum start hcut hB (Nat.lt_succ_self i) hleft hright
  rw [hfull, ← hprefix]
  exact blockJoin_error_le hcut hzero hW hB (i + 1) δ
    (fun j hj => hδ j (by omega)) (fun j hj => hclose j (by omega)) hright

/-- Explicit geometric constant for the accumulated spatial errors. -/
def geometricProfileConstant928 (p : ℝ) : ℝ := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)

theorem geometricProfileConstant928_pos {p : ℝ} (hp : 0 < p) :
    0 < geometricProfileConstant928 p := by
  have hq : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  unfold geometricProfileConstant928
  positivity

theorem geometric_profile_power_sum928 (a i : ℕ) {p : ℝ} (hp : 0 < p) :
    (∑ j ∈ Finset.range (i + 1), ((2 ^ j * a : ℕ) : ℝ) ^ p) ≤
      geometricProfileConstant928 p * ((2 ^ i * a : ℕ) : ℝ) ^ p := by
  let q : ℝ := (2 : ℝ) ^ p
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hp
  have hterm (j : ℕ) : ((2 ^ j * a : ℕ) : ℝ) ^ p = q ^ j * (a : ℝ) ^ p := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg a), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_comm (j : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp_rw [hterm]
  rw [← Finset.sum_mul, geom_sum_eq (ne_of_gt hq)]
  have hfrac : (q ^ (i + 1) - 1) / (q - 1) ≤ q / (q - 1) * q ^ i := by
    apply (div_le_iff₀ (by linarith : 0 < q - 1)).mpr
    rw [mul_assoc, mul_comm (q ^ i), ← mul_assoc, div_mul_cancel₀ _ (by linarith)]
    rw [pow_succ]
    linarith
  have h := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg (Nat.cast_nonneg a) p)
  simpa only [geometricProfileConstant928, q, mul_assoc] using h

theorem geometric_profile_active_scale928 {a T i s : ℕ}
    (hleft : geometricProfileCut928 a T i < s) (hs : s ≤ T) :
    2 ^ i * a ≤ a + s := by
  have hp : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
  have hstart : geometricProfileStart928 a i < s := by
    unfold geometricProfileCut928 at hleft
    omega
  unfold geometricProfileStart928 at hstart
  have he := congrArg (fun n : ℕ => n * a) (Nat.sub_add_cancel hp)
  rw [Nat.add_mul, one_mul] at he
  omega

/-- Per-block errors bounded at nominal geometric scales imply the
desired growing profile on the same paths, including the capped last block. -/
theorem geometric_block_profile928 {d : ℕ} {start : Space d}
    {W : Path d} {B : ℕ → Path d} {a T K : ℕ}
    (hcover : geometricProfileCut928 a T K = T) (hW : W 0 = start)
    (hB : ∀ j, B j 0 = 0) {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p)
    (hclose : ∀ j < K, ∀ u ≤ noiseWindowLength (geometricProfileCut928 a T) j,
      dist (W (geometricProfileCut928 a T j + u))
        (W (geometricProfileCut928 a T j) + B j u) ≤
          A * (geometricProfileNominal928 a T j : ℝ) ^ p) :
    ∀ s ≤ T, dist (W s) (blockJoin start (geometricProfileCut928 a T) B K s) ≤
      A * geometricProfileConstant928 p * ((a : ℝ) + s) ^ p := by
  intro s hs
  have hzero : geometricProfileCut928 a T 0 = 0 := by
    simp [geometricProfileCut928, geometricProfileStart928]
  by_cases hs0 : s = 0
  · subst s
    simp [blockJoin, hB, hW]
    have hconst := (geometricProfileConstant928_pos hp).le
    positivity
  have hspos : 0 < s := by omega
  obtain ⟨i, hi, hleft, hright⟩ := exists_strict_active_block928 hzero hspos (hcover ▸ hs)
  have hnonneg (j : ℕ) : 0 ≤ A * (geometricProfileNominal928 a T j : ℝ) ^ p := by positivity
  have h := blockJoin_error_through_active928 (geometricProfileCut928_monotone a T) hzero hW hB
    hi hleft.le hright (fun j => A * (geometricProfileNominal928 a T j : ℝ) ^ p)
    (fun j _ => hnonneg j) hclose
  have hbase : ((2 ^ i * a : ℕ) : ℝ) ≤ (a : ℝ) + s := by
    exact_mod_cast geometric_profile_active_scale928 hleft hs
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), A * (geometricProfileNominal928 a T j : ℝ) ^ p := h
    _ ≤ ∑ j ∈ Finset.range (i + 1), A * ((2 ^ j * a : ℕ) : ℝ) ^ p := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ hA
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast min_le_left (2 ^ j * a) T) hp.le
    _ = A * ∑ j ∈ Finset.range (i + 1), ((2 ^ j * a : ℕ) : ℝ) ^ p := (Finset.mul_sum _ _ _).symm
    _ ≤ A * (geometricProfileConstant928 p * ((2 ^ i * a : ℕ) : ℝ) ^ p) :=
      mul_le_mul_of_nonneg_left (geometric_profile_power_sum928 a i hp) hA
    _ ≤ A * geometricProfileConstant928 p * ((a : ℝ) + s) ^ p := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hbase hp.le)
        (mul_nonneg hA (geometricProfileConstant928_pos hp).le)

/-- A single finite union controls the entire profile. In particular, the
initial block failure is not counted once per later prefix. -/
theorem geometric_block_profile_probability928 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Ω → Path d) (B : Ω → ℕ → Path d) (start : Space d)
    {a T K : ℕ} (hcover : geometricProfileCut928 a T K = T)
    (hzero : ∀ᵐ ω ∂P, W ω 0 = start ∧ ∀ j, B ω j 0 = 0)
    {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) :
    P {ω | ∃ s ≤ T, A * geometricProfileConstant928 p * ((a : ℝ) + s) ^ p <
      dist (W ω s) (blockJoin start (geometricProfileCut928 a T) (B ω) K s)} ≤
      ∑ j ∈ Finset.range K, P {ω | ∃ u ≤ noiseWindowLength (geometricProfileCut928 a T) j,
        A * (geometricProfileNominal928 a T j : ℝ) ^ p <
          dist (W ω (geometricProfileCut928 a T j + u))
            (W ω (geometricProfileCut928 a T j) + B ω j u)} := by
  let E := fun j => {ω | ∃ u ≤ noiseWindowLength (geometricProfileCut928 a T) j,
    A * (geometricProfileNominal928 a T j : ℝ) ^ p <
      dist (W ω (geometricProfileCut928 a T j + u))
        (W ω (geometricProfileCut928 a T j) + B ω j u)}
  apply (measure_mono_ae (t := ⋃ j ∈ Finset.range K, E j) ?_).trans
    (measure_biUnion_finset_le _ _)
  filter_upwards [hzero] with ω hω
  rintro ⟨s, hs, hbad⟩
  by_contra hnot
  have hclose : ∀ j < K, ∀ u ≤ noiseWindowLength (geometricProfileCut928 a T) j,
      dist (W ω (geometricProfileCut928 a T j + u))
        (W ω (geometricProfileCut928 a T j) + B ω j u) ≤
          A * (geometricProfileNominal928 a T j : ℝ) ^ p := by
    intro j hj u hu
    by_contra hfail
    exact hnot (mem_iUnion.mpr ⟨j, mem_iUnion.mpr
      ⟨Finset.mem_range.mpr hj, u, hu, lt_of_not_ge hfail⟩⟩)
  exact not_lt_of_ge (geometric_block_profile928 hcover hω.1 hω.2 hA hp hclose s hs) hbad

end Capacity.Draft928
