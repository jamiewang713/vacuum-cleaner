import Paper62.BrownianArrayLaw
import Paper62.DyadicPathExtension
import Mathlib.Probability.BrownianMotion.Basic

/-! The continuous dyadic extension has the Brownian finite-dimensional
law at arbitrary real times. For each finite test we adjoin those times
to the countable Gaussian array and identify the values almost surely. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped NNReal ENNReal Topology

namespace Capacity.Paper62

private def gridTimes (j : ℕ) := dyadicTime j.unpair.1 j.unpair.2

theorem dyadicIndex_time_error (t : ℝ≥0) (n : ℕ) :
    dist (dyadicTime n (dyadicIndex n t)) t ≤ (1/2 : ℝ)^n := by
  have hf := Nat.floor_le (show 0 ≤ (t:ℝ)*2^n by positivity)
  have hg := Nat.lt_floor_add_one ((t:ℝ)*2^n)
  rw [NNReal.dist_eq]
  simp only [dyadicTime,dyadicIndex,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_div,
    NNReal.coe_ofNat,one_div,inv_pow,← div_eq_mul_inv]
  have h₂ : (0:ℝ) < 2^n := by positivity
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ h₂).mpr hf)),neg_sub,inv_eq_one_div]
  change (t:ℝ)-(⌊(t:ℝ)*2^n⌋₊ : ℝ)/2^n ≤ 1/2^n
  field_simp
  linarith

private theorem ae_tendsto_anchor {Q : Measure (ℕ → ℝ)} [IsProbabilityMeasure Q]
    {times : ℕ → ℝ≥0} (hQ : BrownianArrayLaw times Q) {t : ℝ≥0} {j : ℕ}
    (hj : times j = t) (i : ℕ → ℕ) (hi : ∀ n, times (i n) = dyadicTime n (dyadicIndex n t)) :
    ∀ᵐ x ∂Q, Tendsto (fun n => x (i n)) atTop (𝓝 (x j)) := by
  let E (n : ℕ) := {x : ℕ → ℝ | (9/10 : ℝ)^n < |x (i n)-x j|}
  let c : ℝ := (1/2)^2/(9/10)^4
  have hA (n : ℕ) : Q.real (E n) ≤ 16*c^n := by
    have h := hQ.increment (i n) j
    rw [hi n,hj] at h
    apply (gaussian_quartic_tail h (by positivity : 0 < (9/10 : ℝ)^n)).trans
    rw [coe_nndist]
    calc
      _ ≤ 16*(((1/2 : ℝ)^n)^2)/(((9/10 : ℝ)^n)^4) := by gcongr; exact dyadicIndex_time_error t n
      _ = 16*c^n := by rw [mul_div_assoc,← pow_mul,← pow_mul,mul_comm n 2,mul_comm n 4,pow_mul,pow_mul,← div_pow]
  have hs := (summable_geometric_of_lt_one (by norm_num [c] : 0 ≤ c) (by norm_num [c] : c < 1)).mul_left 16
  have hfin : (∑' n, Q (E n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hA n)
  filter_upwards [ae_eventually_notMem hfin] with x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num))
  exact hx.mono fun _ hn => le_of_not_gt hn

/-- A scalar Brownian process on a probability space constructed from
the Gaussian projective family. All sample paths are continuous. -/
theorem exists_real_brownian_motion :
    ∃ Q : Measure (ℕ → ℝ), IsProbabilityMeasure Q ∧
      IsBrownianReal (fun t x => dyadicExtension x t) Q := by
  classical
  obtain ⟨Q,hQprob,hQ⟩ := exists_brownian_array_law gridTimes
  let := hQprob
  have hreg : ∀ᵐ x ∂Q, RegularDyadicGrid x := ae_regular_of_dyadic_increments fun n k m j => by
    simpa only [gridTimes,Nat.unpair_pair,dyadicReading] using hQ.increment (Nat.pair n k) (Nat.pair m j)
  refine ⟨Q,hQprob,⟨⟨?_⟩,Eventually.of_forall fun x => (dyadicExtension x).continuous⟩⟩
  intro I
  let := Fintype.toEncodable I
  let g (j : ℕ) := Nat.pair 0 j
  let idx (b : I) := Nat.pair 1 (Encodable.encode b)
  let times (j : ℕ) := if j.unpair.1 = 0 then gridTimes j.unpair.2 else
    ((Encodable.decode (α := I) j.unpair.2).map Subtype.val).getD 0
  have hg (j) : times (g j) = gridTimes j := by simp [times,g]
  have hi (b : I) : times (idx b) = b := by simp [times,idx]; rfl
  obtain ⟨R,hRprob,hR⟩ := exists_brownian_array_law times
  let := hRprob
  let π (x : ℕ → ℝ) (j : ℕ) := x (g j)
  have mπ : Measurable π := measurable_pi_lambda _ fun j => measurable_pi_apply (g j)
  have hπ : R.map π = Q := by
    apply BrownianArrayLaw.unique (t := gridTimes) _ hQ
    simpa only [show times ∘ g = gridTimes from funext hg] using hR.reindex g
  have hreg' : ∀ᵐ x ∂R, RegularDyadicGrid (π x) := by
    apply (ae_map_iff mπ.aemeasurable measurableSet_regularDyadicGrid).mp
    rwa [hπ]
  have he (b : I) : ∀ᵐ x ∂R, dyadicExtension (π x) b = x (idx b) := by
    have h := ae_tendsto_anchor hR (hi b) (fun n => g (Nat.pair n (dyadicIndex n b))) fun n => by
      rw [hg]; simp [gridTimes]
    filter_upwards [hreg',h] with x hx hlim
    exact tendsto_nhds_unique (dyadicExtension_tendsto hx b) hlim
  let F (x : ℕ → ℝ) (b : I) := dyadicExtension x b
  have mF : Measurable F := measurable_pi_lambda _ fun b => measurable_dyadicExtension_eval b
  refine ⟨mF.aemeasurable,?_⟩
  change Q.map F = _
  rw [← hπ,Measure.map_map mF mπ]
  have heq : F ∘ π =ᵐ[R] (fun x b => x (idx b)) := (ae_all_iff.mpr he).mono fun _ h => funext h
  rw [Measure.map_congr heq,hR I idx I (fun b => (hi b).symm ▸ b.2)]
  have hid : (fun (v : I → ℝ) (b : I) => v ⟨times (idx b),(hi b).symm ▸ b.2⟩) = id := by
    funext v b
    exact congrArg v (Subtype.ext (hi b))
  rw [hid,Measure.map_id]

end Capacity.Paper62
