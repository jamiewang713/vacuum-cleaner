import Paper62.DyadicJoinMoment
import Paper62.FiniteMaximumMoment

/-! The two maximal path errors before the Brownian embedding in Section 2.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Capacity.Paper62

/-- Difference at prefix time j between the full fresh run and the
concatenated fresh blocks, using the same proposals on the slab. -/
def slabPrefixError {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (s b k j : ℕ) : (ℕ → Ω) → Space d :=
  intervalEndpoint config s j -
    ∑ i ∈ Finset.range (2^k), partitionEndpoint config (fun l => s+min (l*b) j) i

/-- The first maximum is over the entire slab. The second is over every
block and every time within that block, including its two endpoints. -/
theorem slab_maximal_moments_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      let P := Measure.infinitePi fun _ : ℕ => μ
      ∀ s b k : ℕ, 1 ≤ b → let n := 2^k
      let m := n*b
      m ≤ N → ∀ p : ℝ, 2 ≤ p → 2*Real.log (2*m) ≤ p → p ≤ 100*Real.log (4*N)^2 →
      (eLpNorm (fun w => (Finset.range (m+1)).sup' Finset.nonempty_range_add_one
          (fun j => ‖slabPrefixError config s b k j w‖)) (.ofReal p) P ≤
        .ofReal (432*a*p*Real.sqrt p*Real.sqrt n)) ∧
      (eLpNorm (fun w => ((Finset.range n) ×ˢ (Finset.range (b+1))).sup'
          (Finset.nonempty_product.mpr ⟨Finset.nonempty_range_iff.mpr (by dsimp [n]; positivity),
            Finset.nonempty_range_add_one⟩)
          (fun ij => ‖intervalEndpoint config (s+ij.1*b) ij.2 w‖)) (.ofReal p) P ≤
        .ofReal (720*a*p*Real.sqrt p*Real.sqrt b)) := by
  obtain ⟨hJ,hJ₀,HJ⟩ := dyadic_partition_join_Lp_through_base.{u}
  obtain ⟨hX,hX₀,HX⟩ := ordinary_diffusive_Lp_through_base.{u}
  refine ⟨min hJ hX,lt_min hJ₀ hX₀,?_⟩
  intro h₁ h₁p hh α hα hα₁
  filter_upwards [HJ h₁ h₁p (hh.trans (min_le_left ..)) α hα hα₁,
    HX h₁ h₁p (hh.trans (min_le_right ..)) α hα hα₁,eventually_ge_atTop 1] with d hj hx hd
  intro Ω _ μ _ config hP hc a N P s b k hb n m hmN p hp hlog hup
  have hp₀ : 0 < p := by linarith
  have ha : 0 < a := unitVolumeRadius_pos d
  have hn : 1 ≤ n := Nat.one_le_two_pow
  have hm : 1 ≤ m := Nat.mul_pos hn hb
  have hmb : b ≤ m := by simpa only [one_mul] using Nat.mul_le_mul_right b hn
  have hmn : n ≤ m := by simpa only [mul_one] using Nat.mul_le_mul_left n hb
  have hmX (e l : ℕ) : Measurable (intervalEndpoint config e l) :=
    (measurable_pi_apply l).comp (measurable_intervalPath hc e)
  have hmerror (j : ℕ) : Measurable (slabPrefixError config s b k j) := by
    let t (i : ℕ) := s+min (i*b) j
    have hu (i : ℕ) : Measurable (partitionEndpoint config t i) := hmX _ _
    have hs : Measurable (∑ i ∈ Finset.range n, partitionEndpoint config t i) := by
      change Measurable (fun w => (∑ i ∈ Finset.range n,partitionEndpoint config t i) w)
      simpa only [Finset.sum_apply] using Finset.measurable_sum (Finset.range n) (fun i _ => hu i)
    exact (hmX s j).sub hs
  constructor
  · let R := 216*a*p*Real.sqrt p*Real.sqrt n
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have he (j : ℕ) (hjm : j ≤ m) : eLpNorm (slabPrefixError config s b k j) (.ofReal p) P ≤ .ofReal R := by
      let t (i : ℕ) := s+min (i*b) j
      have ht : Monotone t := fun _ _ h => Nat.add_le_add_left (min_le_min_right _ (Nat.mul_le_mul_right b h)) s
      have h₀ : t 0 = s := by simp [t]
      have hlast : t (2^k) = s+j := congrArg (s+·) (min_eq_right hjm)
      have hlen : t (2^k)-t 0 = j := by rw [h₀,hlast]; omega
      have H := hj hP hc k t ht (hlen ▸ hjm.trans hmN) p hp hup
      rw [hlen,h₀] at H
      exact H
    apply (finite_maximum_Lp _ Finset.nonempty_range_add_one _ (fun j _ => hmerror j) hR hp₀
      (fun j hj => he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.card_range]
    apply (mul_le_mul_of_nonneg_left (finite_maximum_factor hm (show m+1 ≤ 2*m by omega) hp₀ hlog) hR).trans_eq
    dsimp only [R]
    ring
  · let I := (Finset.range n) ×ˢ (Finset.range (b+1))
    have hI : I.Nonempty := Finset.nonempty_product.mpr
      ⟨Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn),Finset.nonempty_range_add_one⟩
    let R := 360*a*p*Real.sqrt p*Real.sqrt b
    have hR : 0 ≤ R := by dsimp [R]; positivity
    let U (ij : ℕ × ℕ) := intervalEndpoint config (s+ij.1*b) ij.2
    have he (ij : ℕ × ℕ) (hi : ij ∈ I) : eLpNorm (U ij) (.ofReal p) P ≤ .ofReal R := by
      have hl : ij.2 ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hi).2)
      have h := hx hP ij.2 (hl.trans (hmb.trans hmN)) p hp hup
      have hpath : MeasurePreserving (intervalPath config (s+ij.1*b)) P (poissonGreedyLaw μ config 0) :=
        ⟨measurable_intervalPath hc _,intervalPath_law hP hc hd _⟩
      change eLpNorm ((fun v : Path d => v ij.2) ∘ intervalPath config _) _ _ ≤ _
      rw [eLpNorm_comp_measurePreserving (measurable_pi_apply _).aestronglyMeasurable hpath]
      apply h.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hl)) (by positivity)
    apply (finite_maximum_Lp I hI U (fun ij _ => hmX _ _) hR hp₀ he).trans
    apply ENNReal.ofReal_le_ofReal
    have hcard : I.card ≤ 2*m := by
      simp only [I,Finset.card_product,Finset.card_range,Nat.mul_add,Nat.mul_one]
      change m+n ≤ 2*m
      omega
    apply (mul_le_mul_of_nonneg_left (finite_maximum_factor hm hcard hp₀ hlog) hR).trans_eq
    dsimp only [R]
    ring

end Capacity.Paper62
