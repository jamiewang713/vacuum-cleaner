import Paper62.BrownianCountableLaw
import Capacity.BrownianIntegerOscillation
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Almost-sure control of adjacent Gaussian increments at all sufficiently
fine dyadic resolutions on each bounded time interval. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace Capacity.Paper62

def dyadicTime (n k : ℕ) : ℝ≥0 := k*(1/2)^n
def dyadicReading (x : ℕ → ℝ) (n k : ℕ) : ℝ := x (Nat.pair n k)

theorem dyadicTime_refine (n k : ℕ) : dyadicTime (n+1) (2*k) = dyadicTime n k := by
  apply NNReal.eq
  simp [dyadicTime,pow_succ]
  ring

theorem dyadicTime_next (n k : ℕ) : dyadicTime n (k+1) = dyadicTime n k+(1/2)^n := by
  simp [dyadicTime,add_mul]

theorem gaussian_quartic_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {r : ℝ} (hr : 0 < r) :
    P.real {w | r < |X w|} ≤ 16*(v : ℝ)^2/r^4 := by
  rcases eq_or_lt_of_le (show 0 ≤ v from v.2) with he | hv
  · subst v
    rw [gaussianReal_zero_var] at hX
    have he : ∀ᵐ w ∂P, w ∉ {w | r < |X w|} := hX.ae_eq_of_dirac.mono fun w hw => by
      simp [hw,hr.le]
    have hzero : P {w | r < |X w|} = 0 := by simpa only [ae_iff,not_not,mem_ofPred_eq] using he
    simp [Measure.real,hzero]
  have hg : HasSubgaussianMGF id v (P.map X) := hX.map_eq ▸ gaussianReal_subgaussian v
  have h := subgaussian_abs_tail (HasSubgaussianMGF.of_map (X := id) (Y := X) hX.aemeasurable hg) hr.le
  let z := r^2/(2*v)
  have hv' : 0 < (v : ℝ) := hv
  have hz : 0 < z := by dsimp [z]; positivity
  have hpow : z^2/2 ≤ Real.exp z := by
    simpa using Real.pow_div_factorial_le_exp z hz.le 2
  apply h.trans
  change 2*Real.exp (-z) ≤ _
  rw [Real.exp_neg]
  calc
    _ ≤ 2*(z^2/2)⁻¹ := by gcongr
    _ = _ := by dsimp [z]; field_simp; ring

theorem ae_regular_of_dyadic_increments {Q : Measure (ℕ → ℝ)} [IsProbabilityMeasure Q]
    (hdiff : ∀ n k m j, HasLaw (fun x => dyadicReading x n k-dyadicReading x m j)
      (gaussianReal 0 (nndist (dyadicTime n k) (dyadicTime m j))) Q) :
    ∀ᵐ x ∂Q, (∀ n k, dyadicReading x (n+1) (2*k) = dyadicReading x n k) ∧
      ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k < K*2^n,
        |dyadicReading x n (k+1)-dyadicReading x n k| ≤ (9/10 : ℝ)^n := by
  have hgrid (n k : ℕ) : ∀ᵐ x ∂Q, dyadicReading x (n+1) (2*k) = dyadicReading x n k := by
    have h := hdiff (n+1) (2*k) n k
    rw [dyadicTime_refine,nndist_self,gaussianReal_zero_var] at h
    exact h.ae_eq_of_dirac.mono fun _ hx => sub_eq_zero.mp hx
  have hmod (K : ℕ) : ∀ᵐ x ∂Q, ∀ᶠ n : ℕ in atTop, ∀ k < K*2^n,
      |dyadicReading x n (k+1)-dyadicReading x n k| ≤ (9/10 : ℝ)^n := by
    let E (n k : ℕ) := {x : ℕ → ℝ | (9/10 : ℝ)^n < |dyadicReading x n (k+1)-dyadicReading x n k|}
    let A (n : ℕ) := ⋃ k ∈ Finset.range (K*2^n), E n k
    let c : ℝ := (1/2)/(9/10)^4
    have hc₀ : 0 ≤ c := by norm_num [c]
    have hc₁ : c < 1 := by norm_num [c]
    have hb (n k : ℕ) : Q.real (E n k) ≤ 16*(((1/2 : ℝ)^n)^2)/(((9/10 : ℝ)^n)^4) := by
      have h := hdiff n (k+1) n k
      rw [dyadicTime_next] at h
      have he : nndist (dyadicTime n k+(1/2)^n) (dyadicTime n k) = (1/2 : ℝ≥0)^n := by
        rw [NNReal.nndist_eq,max_eq_left,add_tsub_cancel_left]
        simp [tsub_eq_zero_of_le (le_add_of_nonneg_right zero_le)]
      rw [he] at h
      simpa only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
        gaussian_quartic_tail h (r := (9/10 : ℝ)^n) (by positivity)
    have hA (n) : Q.real (A n) ≤ (16*K)*c^n := by
      apply (measureReal_biUnion_finset_le _ _).trans
      apply (Finset.sum_le_sum (fun k _ => hb n k)).trans_eq
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      have he : (2 : ℝ)^n*(((1/2 : ℝ)^n)^2/((9/10 : ℝ)^n)^4) = c^n := by
        rw [← pow_mul,← pow_mul,mul_comm n 2,mul_comm n 4,pow_mul,pow_mul,
          ← div_pow,← mul_pow]
        congr 1
        norm_num [c]
      calc
        _ = (16*K)*((2 : ℝ)^n*(((1/2 : ℝ)^n)^2/((9/10 : ℝ)^n)^4)) := by ring
        _ = _ := by rw [he]
    have hsum := (summable_geometric_of_lt_one hc₀ hc₁).mul_left (16*(K : ℝ))
    have hfin : (∑' n, Q (A n)) ≠ ∞ := by
      have hle : (∑' n, Q (A n)) ≤ ∑' n, ENNReal.ofReal ((16*K)*c^n) := ENNReal.tsum_le_tsum fun n => by
        simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hA n)
      exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top hle
    filter_upwards [ae_eventually_notMem hfin] with x hx
    filter_upwards [hx] with n hn
    intro k hk
    exact le_of_not_gt fun hu => hn (mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,hu⟩)
  exact (ae_all_iff.mpr (fun n => ae_all_iff.mpr (hgrid n))).and (ae_all_iff.mpr hmod)

/-- The countable Gaussian array agrees at repeated times on every level.
On each interval [0,K], adjacent jumps are eventually at most (9/10)^n,
simultaneously over the whole dyadic grid at that resolution. -/
theorem exists_dyadic_brownian_grid :
    ∃ Q : Measure (ℕ → ℝ), IsProbabilityMeasure Q ∧ IsGaussianProcess (fun i x => x i) Q ∧
      (∀ n k, HasLaw (fun x => dyadicReading x n k) (gaussianReal 0 (dyadicTime n k)) Q) ∧
      (∀ n k m j, HasLaw (fun x => dyadicReading x n k-dyadicReading x m j)
        (gaussianReal 0 (nndist (dyadicTime n k) (dyadicTime m j))) Q) ∧
      ∀ᵐ x ∂Q, (∀ n k, dyadicReading x (n+1) (2*k) = dyadicReading x n k) ∧
        ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k < K*2^n,
          |dyadicReading x n (k+1)-dyadicReading x n k| ≤ (9/10 : ℝ)^n := by
  let t (i : ℕ) := dyadicTime i.unpair.1 i.unpair.2
  obtain ⟨Q,hQ,hG,h₁,h₂⟩ := countable_brownian_gaussian_process t
  let := hQ
  have hdiff (n k m j : ℕ) : HasLaw (fun x => dyadicReading x n k-dyadicReading x m j)
      (gaussianReal 0 (nndist (dyadicTime n k) (dyadicTime m j))) Q := by
    simpa only [t,Nat.unpair_pair,dyadicReading] using h₂ (Nat.pair n k) (Nat.pair m j)
  refine ⟨Q,hQ,hG,fun n k => ?_,hdiff,ae_regular_of_dyadic_increments hdiff⟩
  simpa only [t,Nat.unpair_pair,dyadicReading] using h₁ (Nat.pair n k)

end Capacity.Paper62
