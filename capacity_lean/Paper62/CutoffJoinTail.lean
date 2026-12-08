import Paper62.CutoffJoin

/-! The geometric tail of the cutoff join in (2.1). -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

variable {d : ℕ} {Ω : Type*}
local notation "Stream" => ℕ → Ω × sphere (0 : Space d) 1

theorem cutoffJoin_measurable [MeasurableSpace Ω] (a : ℝ) {config : Ω → Configuration d}
    (hc : Measurable config) (s b l : ℕ) : Measurable (cutoffJoin a config s b l) :=
  ((cutoffBlockState_measurable a hc s (s+b+l)).sub (cutoffBlockState_measurable a hc s (s+b))).sub
    (cutoffBlockState_measurable a hc (s+b) (s+b+l))

theorem cutoffJoin_shift (a : ℝ) (config : Ω → Configuration d) (s b l : ℕ) (w : Stream) :
    cutoffJoin a config s b l w = cutoffJoin a config 0 b l (noiseTail s w) := by
  have h₀ : noiseTail 0 (noiseTail s w) = noiseTail s w := by funext i; simp [noiseTail]
  have hb : noiseTail b (noiseTail s w) = noiseTail (s+b) w := by funext i; simp [noiseTail,Nat.add_assoc]
  simp only [cutoffJoin,cutoffBlockState,Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel_left,h₀,hb,
    show s+b+l-s = b+l by omega]

private theorem cutoffBlock_step_le {a : ℝ} (ha : 0 ≤ a) (config : Ω → Configuration d)
    (b i : ℕ) (hb : b ≤ i) (w : Stream) :
    ‖(cutoffBlockState a config b w (i+1)).1 - (cutoffBlockState a config b w i).1‖ ≤ 1.05*a := by
  have h := (cutoffStep_invariants ha (cutoffBlockState a config b w i)
    (config ((noiseTail b w) (i-b)).1) (((noiseTail b w) (i-b)).2)).1
  rw [dist_eq_norm] at h
  unfold cutoffBlockState
  rw [show i+1-b = (i-b)+1 by omega]
  exact h

/-- Each unequal pair of increments contributes at most two step caps to
the norm of the join. Coincident increments cancel exactly. -/
theorem cutoffJoin_le_mismatches {a : ℝ} (ha : 0 ≤ a) (config : Ω → Configuration d)
    (b l : ℕ) (w : Stream) :
    ‖cutoffJoin a config 0 b l w‖ ≤ (2*(1.05*a)) *
      (((Finset.Icc 1 (b+l)).filter (fun i => b < i ∧ cutoffMismatch a config b i w)).card : ℝ) := by
  let X (r t : ℕ) := (cutoffBlockState a config r w t).1
  let P (i : ℕ) := b < i ∧ cutoffMismatch a config b i w
  let I (j : ℕ) := (Finset.Icc 1 (b+j)).filter P
  simp only [cutoffJoin,Nat.zero_add]
  change ‖X 0 (b+l) - X 0 b - X b (b+l)‖ ≤ (2*(1.05*a))*(I l).card
  induction l with
  | zero =>
    have h : X b b = 0 := by simp [X,cutoffBlockState,sampledCutoffRun,cutoffRun]
    rw [Nat.add_zero,h,sub_self,sub_zero,norm_zero]
    positivity
  | succ j ih =>
    let t := b+j
    let e := (X 0 (t+1)-X 0 t) - (X b (t+1)-X b t)
    have he : X 0 (b+(j+1)) - X 0 b - X b (b+(j+1)) =
        (X 0 t-X 0 b-X b t)+e := by dsimp only [t,e]; abel_nf
    have hI : Finset.Icc 1 (b+(j+1)) = insert (t+1) (Finset.Icc 1 t) := by
      ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; dsimp [t]; omega
    have hnot : t+1 ∉ I j := fun hi => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2; dsimp [t] at *; omega
    by_cases hP : P (t+1)
    · have hc : (I (j+1)).card = (I j).card+1 := by
        change ((Finset.Icc 1 (b+(j+1))).filter P).card = _
        rw [hI,Finset.filter_insert,if_pos hP,Finset.card_insert_of_notMem hnot]
      have hnorm := norm_sub_le (X 0 (t+1)-X 0 t) (X b (t+1)-X b t)
      have hh : ‖e‖ ≤ 2*(1.05*a) := hnorm.trans (by
        linarith only [cutoffBlock_step_le ha config 0 t (Nat.zero_le _) w,cutoffBlock_step_le ha config b t (by dsimp [t]; omega) w])
      rw [he,hc,Nat.cast_add,Nat.cast_one]
      exact (norm_add_le _ _).trans (by linarith only [ih,hh])
    · have hc : I (j+1) = I j := by
        change (Finset.Icc 1 (b+(j+1))).filter P = _
        rw [hI,Finset.filter_insert,if_neg hP]
      have hz : e = 0 := by
        apply sub_eq_zero.mpr
        by_contra hne
        apply hP
        exact ⟨by dsimp [t]; omega,by simpa only [cutoffMismatch,Nat.add_one_sub_one] using hne⟩
      rw [he,hz,add_zero,hc]
      exact ih

theorem cutoffJoin_le_length {a : ℝ} (ha : 0 ≤ a) (config : Ω → Configuration d) (s b l : ℕ) (w : Stream) :
    ‖cutoffJoin a config s b l w‖ ≤ (2*(1.05*a))*(b+l : ℕ) := by
  rw [cutoffJoin_shift]
  apply (cutoffJoin_le_mismatches ha config b l _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Nat.cast_le.mpr ((Finset.card_filter_le ..).trans (by simp [Nat.card_Icc]))

/-- The tail in (2.1) in physical units. Every deterministic interval and
every split use the original shared stream, including after unequal increments. -/
theorem cutoff_join_tail.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ 2*Real.exp (Real.exp (α*d)) → ∀ n ≤ N,
      let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ start b l : ℕ, b+l ≤ n → ∀ k : ℕ,
      π {w | 2*(1.05*a)*k < ‖cutoffJoin a config start b l w‖} ≤
        (1/2 : ℝ≥0∞)^k + 2*ENNReal.ofReal (Real.exp (-2*(Real.log (4*N))^8)) := by
  obtain ⟨hp₀,hp_pos,hpairs⟩ := sparse_cutoff_pair_retry.{u}
  obtain ⟨ho₀,ho_pos,hocc⟩ := sparse_cutoff_occupation.{u}
  refine ⟨min hp₀ ho₀,lt_min hp_pos ho_pos,?_⟩
  intro h₁ hh_pos hh α hα hαh
  filter_upwards [hpairs,hocc h₁ hh_pos (le_trans hh (min_le_right ..)) α hα hαh] with d hpair hocc
  intro hd Ω _ μ _ config hp hc N hN hmax n hn a Y π hret start b l hlen k
  let m := b+l
  let H := Real.exp (h₁*d)
  let ε := ENNReal.ofReal (Real.exp (-2*(Real.log (4*N))^8))
  let E := {w | 2*(1.05*a)*k < ‖cutoffJoin a config 0 b l w‖}
  let D (r : ℕ) := {w | ¬ cutoffBlockSparse a H config r m w}
  let V (i : ℕ) (w : ℕ → Ω × sphere (0 : Space d) 1) := b < i ∧ cutoffMismatch a config b i w ∧
    cutoffBlockSparse a H config 0 i w ∧ cutoffBlockSparse a H config b i w
  let M := {w | k < ((Finset.Icc 1 m).filter (fun i => V i w)).card}
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  have hshift (r : ℕ) (T : Set (ℕ → Ω × sphere (0 : Space d) 1)) (hT : MeasurableSet T) :
      π (noiseTail r ⁻¹' T) = π T := by
    rw [← Measure.map_apply (measurable_noiseTail r) hT,show π.map (noiseTail r) = π from noiseTail_law ν r]
  have hD (r : ℕ) : π (D r) ≤ ε := by
    let T := {w | ¬ sparsePositions a H (fun i => (Y (0,∅) w i).1) (m-r)}
    have hT : MeasurableSet T := ((isClosed_sparsePositions a H (m-r)).measurableSet.preimage
      (measurable_pi_lambda _ (fun i => sampledCutoffRun_tip_measurable a hc (0,∅) MeasurableSet.empty i))).compl
    change π (noiseTail r ⁻¹' T) ≤ _
    rw [hshift _ _ hT]
    exact hocc hd hp hc N hN hmax (m-r) (by dsimp [m]; omega)
      (fun j hj hj' => hret j hj (by dsimp [m] at hj'; omega))
  have hM : π M ≤ (1/4 : ℝ≥0∞)^k :=
    cutoff_join_mismatch_count hd hc a H b m k (fun s z hs hz j hj =>
      hpair hd h₁ (hh.trans (min_le_left ..)) hp hc n hret hs hz j (by dsimp [m] at hj; omega))
  have hsub : E ⊆ M ∪ (D 0 ∪ D b) := by
    intro w hw
    by_cases h₀ : ¬ cutoffBlockSparse a H config 0 m w
    · exact Or.inr (Or.inl h₀)
    by_cases hb : ¬ cutoffBlockSparse a H config b m w
    · exact Or.inr (Or.inr hb)
    have he : (Finset.Icc 1 m).filter (fun i => V i w) =
        (Finset.Icc 1 m).filter (fun i => b < i ∧ cutoffMismatch a config b i w) := by
      apply Finset.filter_congr
      intro i hi
      have him := (Finset.mem_Icc.mp hi).2
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,sparsePositions_mono (not_not.mp h₀) (by omega),
        sparsePositions_mono (not_not.mp hb) (by omega)⟩⟩
    apply Or.inl
    change k < ((Finset.Icc 1 m).filter (fun i => V i w)).card
    rw [he]
    by_contra! hh'
    exact hw.not_ge ((cutoffJoin_le_mismatches (unitVolumeRadius_pos d).le config b l w).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh') (by have := unitVolumeRadius_pos d; positivity)))
  have hE : MeasurableSet E := measurableSet_lt measurable_const (cutoffJoin_measurable a hc 0 b l).norm
  have he : {w | 2*(1.05*a)*k < ‖cutoffJoin a config start b l w‖} = noiseTail start ⁻¹' E := by
    apply Set.ext
    intro w
    change (2*(1.05*a)*k < ‖cutoffJoin a config start b l w‖) ↔
      (2*(1.05*a)*k < ‖cutoffJoin a config 0 b l (noiseTail start w)‖)
    rw [cutoffJoin_shift a config start b l w]
  rw [he,hshift _ _ hE]
  apply (((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add hM ((measure_union_le _ _).trans (add_le_add (hD 0) (hD b))))).trans
  rw [two_mul]
  apply add_le_add_left
  exact pow_le_pow_left' (by gcongr; norm_num) _

end Capacity.Paper62
