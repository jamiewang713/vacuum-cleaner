import Paper62.SlabPathMoments
import Paper62.ClockDeviation

/-! Comparing the full walk with the sum of completed blocks, also inside
the last block and at the final time of a slab. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Capacity.Paper62

theorem slab_block_of_le {n b j : ℕ} (hn : 0 < n) (hb : 0 < b) (hj : j ≤ n*b) :
    ∃ q < n, ∃ r ≤ b, j = q*b+r := by
  rcases hj.eq_or_lt with rfl | hlt
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨i,Nat.lt_succ_self _,b,le_rfl,Nat.succ_mul _ _⟩
  · exact ⟨j/b,(Nat.div_lt_iff_lt_mul hb).mpr hlt,j%b,(Nat.mod_lt j hb).le,
      by simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div j b).symm⟩

private theorem clipped_block_leaves {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : Ω → Configuration d) (w : ℕ → Ω) (s b n q r : ℕ) (hq : q < n) (hr : r ≤ b) :
    (∑ i ∈ Finset.range n, partitionEndpoint cfg (fun l => s+min (l*b) (q*b+r)) i w) =
      exitPrefixSum (fun i : Fin n => intervalEndpoint cfg (s+i.val*b) b w) q +
        intervalEndpoint cfg (s+q*b) r w := by
  let X i := intervalEndpoint cfg (s+i*b) b w
  let V := intervalEndpoint cfg (s+q*b) r w
  have hleaf (i : ℕ) :
      partitionEndpoint cfg (fun l => s+min (l*b) (q*b+r)) i w =
      (if i < q then X i else 0)+(if i = q then V else 0) := by
    rcases lt_trichotomy i q with h | rfl | h
    · have h₁ := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
      have h₂ := Nat.mul_le_mul_right b h.le
      rw [Nat.succ_mul] at h₁
      simp [partitionEndpoint,Nat.succ_mul,min_eq_left (show i*b ≤ q*b+r by omega),
        min_eq_left (show i*b+b ≤ q*b+r by omega),← Nat.add_assoc,X,h,h.ne]
    · simp [partitionEndpoint,min_eq_right (show i*b+r ≤ (i+1)*b by rw [Nat.succ_mul]; omega),← Nat.add_assoc,V]
    · have h₁ := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
      have h₂ : q*b+r ≤ i*b := by rw [Nat.succ_mul] at h₁; omega
      have h₃ : q*b+r ≤ (i+1)*b := h₂.trans (Nat.mul_le_mul_right b (Nat.le_succ _))
      simp [partitionEndpoint,min_eq_right h₂,min_eq_right h₃,h.not_gt,h.ne',intervalEndpoint,intervalPath,
        Demon.samplePath,Demon.initialObservation]
      rfl
  simp_rw [hleaf]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr hq)]
  unfold exitPrefixSum
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < q then X i else 0)]

/-- The incomplete block contributes just its own displacement, in addition
to the clipped dyadic joins defining the full path error. -/
theorem full_prefix_sub_blocks {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (cfg : Ω → Configuration d)
    (w : ℕ → Ω) (s b k q r : ℕ) (hq : q < 2^k) (hr : r ≤ b) :
    intervalEndpoint cfg s (q*b+r) w -
      exitPrefixSum (fun i : Fin (2^k) => intervalEndpoint cfg (s+i.val*b) b w) q =
      slabPrefixError cfg s b k (q*b+r) w + intervalEndpoint cfg (s+q*b) r w := by
  simp only [slabPrefixError,Pi.sub_apply,Finset.sum_apply,clipped_block_leaves cfg w s b _ q r hq hr]
  abel

private theorem finite_max_measurable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (I : Finset ι) (hI : I.Nonempty)
    (F : ι → Ω → E) (hm : ∀ i, Measurable (F i)) :
    Measurable (fun w => I.sup' hI (fun i => ‖F i w‖)) := by
  have h := Finset.measurable_sup' hI (f := fun i w => ‖F i w‖) (fun i _ => (hm i).norm)
  simpa only [Finset.sup'_apply] using (show Measurable (fun w => (I.sup' hI (fun i w => ‖F i w‖)) w) from h)

/-- The spatial error made by retaining only completed blocks, on the same
innovation stream, simultaneously for all blocks and all prefix times. -/
theorem slab_prefix_grid_tail_through_base.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {cfg : Ω → Configuration d}, UnitPoissonCountLaw μ cfg → Measurable cfg →
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      ∀ s b k : ℕ, 1 ≤ b → let n := 2^k
      let m := n*b
      m ≤ N → ∀ p : ℝ, 2 ≤ p → 2*Real.log (2*m) ≤ p → p ≤ 100*Real.log (4*N)^2 →
      P {w | ∃ q < n, ∃ r ≤ b,
        Real.exp 1*p*Real.sqrt p*(432*Real.sqrt n+720*Real.sqrt b) <
        ‖a⁻¹ • intervalEndpoint cfg s (q*b+r) w -
          exitPrefixSum (fun i : Fin n => a⁻¹ • intervalEndpoint cfg (s+i.val*b) b w) q‖} ≤
        2*ENNReal.ofReal (Real.exp (-p)) := by
  obtain ⟨h₀,hh,H⟩ := slab_maximal_moments_through_base.{u}
  refine ⟨h₀,hh,?_⟩
  intro h₁ hh₁ hh₂ α hα hsmall
  filter_upwards [H h₁ hh₁ hh₂ α hα hsmall] with d hx
  intro Ω _ μ _ cfg hp hc P a N s b k hb n m hN p h₂ hlog hup
  obtain ⟨hJ,hI⟩ := hx hp hc s b k hb hN p h₂ hlog hup
  let J := slabPrefixError cfg s b k
  let U (i : ℕ × ℕ) := intervalEndpoint cfg (s+i.1*b) i.2
  let I := (Finset.range n) ×ˢ (Finset.range (b+1))
  have hn : 0 < n := Nat.two_pow_pos _
  have hi : I.Nonempty := Finset.nonempty_product.mpr
    ⟨Finset.nonempty_range_iff.mpr hn.ne',Finset.nonempty_range_add_one⟩
  let F (w : ℕ → Ω) := (Finset.range (m+1)).sup' Finset.nonempty_range_add_one (fun j => ‖J j w‖)
  let G (w : ℕ → Ω) := I.sup' hi (fun i => ‖U i w‖)
  have me (l j : ℕ) : Measurable (intervalEndpoint cfg l j) :=
    (measurable_pi_apply j).comp (measurable_intervalPath hc l)
  have mJ (j) : Measurable (J j) := by
    apply (me s j).sub
    let t i := s+min (i*b) j
    change Measurable (fun w => (∑ i ∈ Finset.range n,partitionEndpoint cfg t i) w)
    simpa only [Finset.sum_apply] using Finset.measurable_sum (Finset.range n)
      (fun i _ => show Measurable (partitionEndpoint cfg t i) from me _ _)
  have mF : Measurable F := finite_max_measurable _ _ J mJ
  have mG : Measurable G := finite_max_measurable _ _ U (fun i => me _ _)
  have ha : 0 < a := unitVolumeRadius_pos d
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp' : 0 < p := by linarith
  let R := 432*a*p*Real.sqrt p*Real.sqrt n
  let S := 720*a*p*Real.sqrt p*Real.sqrt b
  have hF := exp_tail_of_Lp (f := F) mF.aestronglyMeasurable hp' (by dsimp [R]; positivity : 0 < R) hJ
  have hG := exp_tail_of_Lp (f := G) mG.aestronglyMeasurable hp' (by dsimp [S]; positivity : 0 < S) hI
  rw [two_mul]
  apply (measure_mono (t := {w | Real.exp 1*R < ‖F w‖} ∪ {w | Real.exp 1*S < ‖G w‖}) ?_).trans
    ((measure_union_le _ _).trans (add_le_add hF hG))
  rintro w ⟨q,hq,r,hr,hbad⟩
  by_contra! h
  have h₁ := Finset.le_sup' (fun j => ‖J j w‖)
    (Finset.mem_range.mpr (show q*b+r < m+1 by
      have hmul := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at hmul
      dsimp [m]; omega))
  have hmem : (q,r) ∈ I := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq,Finset.mem_range.mpr (Nat.lt_succ_of_le hr)⟩
  have h₂' := Finset.le_sup' (fun i => ‖U i w‖) hmem
  have h₃ := norm_add_le (J (q*b+r) w) (U (q,r) w)
  have h₄ : ‖J (q*b+r) w‖ ≤ Real.exp 1*R := h₁.trans ((Real.le_norm_self (F w)).trans (le_of_not_gt (fun h' => h (Or.inl h'))))
  have h₅ : ‖U (q,r) w‖ ≤ Real.exp 1*S := h₂'.trans ((Real.le_norm_self (G w)).trans (le_of_not_gt (fun h' => h (Or.inr h'))))
  have he : exitPrefixSum (fun i : Fin n => a⁻¹ • intervalEndpoint cfg (s+i.val*b) b w) q =
      a⁻¹ • exitPrefixSum (fun i : Fin n => intervalEndpoint cfg (s+i.val*b) b w) q := by
    simp only [exitPrefixSum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [he,← smul_sub,full_prefix_sub_blocks cfg w s b k q r hq hr,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le),mul_comm a⁻¹,← div_eq_mul_inv,lt_div_iff₀ ha] at hbad
  change _ < ‖J (q*b+r) w+U (q,r) w‖ at hbad
  dsimp only [R,S] at h₄ h₅
  linarith only [h₃,h₄,h₅,hbad]

end Capacity.Paper62
