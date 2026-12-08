import Capacity.PrefixConcatenation
import Mathlib.Tactic

/-! The geometric margin and numerical closure of the conditional Lemma 5
ladder. These are proved implications, not extra stochastic assumptions.
The initial block is derived in AnnularSeedScale. The Brownian section
estimate and their stochastic assembly remain necessary for an end-to-end
theorem about the original path law. -/

noncomputable section

open MeasureTheory Set Metric

namespace Capacity

/-- The Brownian protected ball has enough room for both comparison errors.
The endpoint margin is checked separately from the outer obstacle shell. -/
theorem protectedAnnularBlock_of_comparison {d : ℕ} {L w a b δ e : ℝ}
    {n m : ℕ} (u v B : Path d)
    (houter : w + δ + e ≤ a / 4) (hend : δ + e ≤ b)
    (hstay : ∀ s, 1 ≤ s → s ≤ m → B s ∈ ball 0 (L - a / 4))
    (hterminal : B m ∈ ball 0 (L - 2 * b))
    (hclose : ∀ s, 1 ≤ s → s ≤ m → dist (u n + v s) (B s) ≤ e)
    (hm : 1 ≤ m) :
    (u, v) ∈ protectedAnnularBlock L w b δ n m := by
  refine ⟨?_, ?_⟩
  · intro s hs hsm
    have hb : dist (B s) 0 < L - a / 4 := hstay s hs hsm
    have ht := dist_triangle (u n + v s) (B s) 0
    have hc := hclose s hs hsm
    change dist (u n + v s) 0 < L - w - δ
    linarith
  · have hb : dist (B m) 0 < L - 2 * b := hterminal
    have ht := dist_triangle (u n + v m) (B m) 0
    have hc := hclose m hm le_rfl
    change dist (u n + v m) 0 < L - b - δ
    linarith

/-- Each rung spends at most half its main term on its unconditional error.
The conclusion retains the telescoping spatial ratio exactly. -/
theorem annular_ladder_lower (P a err : ℕ → ℝ) {N : ℕ} {p θ h : ℝ}
    (hθ : 0 ≤ θ) (ha : ∀ i ≤ N, 0 < a i) (ha0 : a 0 = h)
    (hinit : p ≤ P 0)
    (hstep : ∀ i < N, (2 * θ) * a i / a (i + 1) * P i - err i ≤ P (i + 1))
    (hbudget : ∀ i < N, err i ≤ p * θ ^ (i + 1) * h / a (i + 1)) :
    ∀ i ≤ N, p * θ ^ i * h / a i ≤ P i := by
  intro i hi
  induction i with
  | zero =>
      have hh : h ≠ 0 := ha0 ▸ (ha 0 (by omega)).ne'
      simpa [ha0, hh] using hinit
  | succ i ih =>
      have hiN : i < N := by omega
      have hai := ha i (by omega)
      have hai1 := ha (i + 1) hi
      have hmul := mul_le_mul_of_nonneg_left (ih (by omega))
        (show 0 ≤ (2 * θ) * a i / a (i + 1) by positivity)
      have hid : (2 * θ) * a i / a (i + 1) * (p * θ ^ i * h / a i) =
          2 * (p * θ ^ (i + 1) * h / a (i + 1)) := by
        rw [pow_succ]
        field_simp
      rw [hid] at hmul
      linarith [hstep i hiN, hbudget i hiN]

/-- A uniform quadratic threshold makes every stretched-log error smaller
than exp(-6x). Here x is the preceding log-depth and ell is log(split time).
No conditional probability estimate is used. -/
theorem annular_stretched_log_error_le {C b x ell : ℝ}
    (hC : 1 ≤ C) (hb : 0 < b) (hx : 1 ≤ x)
    (hthreshold : (6 + Real.log C) / (4 * b) ≤ x) (hell : 2 * x ≤ ell) :
    C * Real.exp (-b * ell ^ 2) ≤ Real.exp (-6 * x) := by
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have hCx : Real.log C ≤ Real.log C * x := le_mul_of_one_le_right hlog hx
  have hthreshold' := (div_le_iff₀ (by positivity : 0 < 4 * b)).mp hthreshold
  have hquad := pow_le_pow_left₀ (by linarith : 0 ≤ 2 * x) hell 2
  have hquadb := mul_le_mul_of_nonneg_left hquad hb.le
  have htx := mul_le_mul_of_nonneg_right hthreshold' (by linarith : 0 ≤ x)
  conv_lhs => rw [← Real.exp_log (by linarith : 0 < C), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The geometric loss theta^j is no smaller than exp(-x) on the selected
ladder once its initial log-depth dominates 10 log(1/theta). -/
theorem annular_geometric_loss_le {θ x x₀ : ℝ} {j : ℕ}
    (hθ : 0 < θ) (hsize : 10 * Real.log (1 / θ) ≤ x₀)
    (hj : (j : ℝ) * x₀ ≤ 10 * x) :
    Real.exp (-x) ≤ θ ^ j := by
  have h := mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  simp only [one_div, Real.log_inv] at h
  calc
    _ ≤ Real.exp ((j : ℝ) * Real.log θ) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = θ ^ j := by rw [Real.exp_nat_mul, Real.exp_log hθ]

/-- The common exponential lower bound fits inside the rung's induction
budget. Its premises are explicit deterministic inequalities on the ladder. -/
theorem annular_exp_le_rung_budget {p θ h a x x₀ : ℝ} {j : ℕ}
    (hθ : 0 < θ) (hh : 1 ≤ h) (ha : 0 < a) (hx₀ : 0 ≤ x₀)
    (hx : x₀ ≤ x) (hp : Real.exp (-3 * x₀) ≤ p)
    (hascale : a ≤ Real.exp (6 * x / 5))
    (hsize : 10 * Real.log (1 / θ) ≤ x₀)
    (hj : (j : ℝ) * x₀ ≤ 10 * x) :
    Real.exp (-6 * x) ≤ p * θ ^ j * h / a := by
  have hxnonneg : 0 ≤ x := hx₀.trans hx
  have hp' : Real.exp (-3 * x) ≤ p :=
    (Real.exp_le_exp.mpr (by linarith)).trans hp
  have hp0 : 0 ≤ p := (Real.exp_nonneg _).trans hp'
  have hθj := annular_geometric_loss_le hθ hsize hj
  have hprod : Real.exp (-4 * x) ≤ p * θ ^ j * h := by
    calc
      _ = Real.exp (-3 * x) * Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ p * θ ^ j := mul_le_mul hp' hθj (Real.exp_nonneg _) (by positivity)
      _ ≤ p * θ ^ j * h := le_mul_of_one_le_right (by positivity) hh
  apply (le_div_iff₀ ha).mpr
  calc
    _ ≤ Real.exp (-6 * x) * Real.exp (6 * x / 5) :=
      mul_le_mul_of_nonneg_left hascale (Real.exp_nonneg _)
    _ ≤ Real.exp (-4 * x) := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    _ ≤ _ := hprod

/-- All unconditional errors are absorbed under one uniform initial threshold.
This combines the numerical bounds used by `annular_ladder_lower`. -/
theorem annular_error_fits_rung_budget {C b p θ h a x x₀ ell : ℝ} {j : ℕ}
    (hC : 1 ≤ C) (hb : 0 < b) (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x)
    (hthreshold : (6 + Real.log C) / (4 * b) ≤ x₀) (hell : 2 * x ≤ ell)
    (hθ : 0 < θ) (hh : 1 ≤ h) (ha : 0 < a)
    (hp : Real.exp (-3 * x₀) ≤ p) (hascale : a ≤ Real.exp (6 * x / 5))
    (hsize : 10 * Real.log (1 / θ) ≤ x₀) (hj : (j : ℝ) * x₀ ≤ 10 * x) :
    C * Real.exp (-b * ell ^ 2) ≤ p * θ ^ j * h / a :=
  (annular_stretched_log_error_le hC hb (hx₀.trans hx) (hthreshold.trans hx) hell).trans
    (annular_exp_le_rung_budget hθ hh ha (by linarith) hx hp hascale hsize hj)

/-- The final logarithmic loss is smaller than L^(1/100), with explicit
thresholds. The constant c may be arbitrarily small but must be positive. -/
theorem annular_polylog_absorbed {c M L : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hL : 0 < L) (hu : 1 ≤ Real.log L)
    (hsize : (400 * M) ^ 2 ≤ Real.log L)
    (hconstant : 200 * (-Real.log c) ≤ Real.log L) :
    L ^ (-(101 / 100 : ℝ)) ≤ c * L ^ (-1 : ℝ) * (Real.log L) ^ (-M) := by
  let u := Real.log L
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hs : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu0.le
  have h400 : 400 * M ≤ Real.sqrt u := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg u)).mp
    simpa only [hs] using hsize
  have hlog : Real.log u ≤ 2 * Real.sqrt u := by
    have h := Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hprod := mul_le_mul_of_nonneg_right h400 (Real.sqrt_nonneg u)
  have hMlog := mul_le_mul_of_nonneg_left hlog hM
  have hbudget : M * Real.log u - Real.log c ≤ u / 100 := by
    dsimp [u] at hs hprod hMlog ⊢
    nlinarith
  rw [Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hL,
    Real.rpow_def_of_pos hu0]
  conv_rhs => rw [← Real.exp_log hc, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [u] at hbudget
  linarith

end Capacity
