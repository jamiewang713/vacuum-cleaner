import Paper62.EscapeLevelBounds
import Paper62.EscapeDyadicIntegral

/-! Equation (3.2), uniformly over the completed prefixes and all
radii of the next actual query when the spending budget holds. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62

theorem unbuffered_capacity_zero_lag {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (D : Set (Space d)) {U : Set (Space d)}
    (mU : MeasurableSet U) (x : Space d) (s : ℝ) {A : Set (Space d)} (mA : MeasurableSet A) (H : ℕ) :
    unbufferedEscapeCapacity μ cfg D U x s A 0 H = 0 := by
  let Q := ball x (2*s)
  have h (z : Space d) (hz : z ∈ Q) : escapeProbability μ cfg D U Q A 0 H z = 0 := by
    unfold escapeProbability poissonGreedyLaw
    rw [Measure.map_apply_of_aemeasurable (hp.greedyPath_aemeasurable z)
      (measurableSet_capacityEscapeEvent D mU measurableSet_ball mA 0 H)]
    apply measure_mono_null (t := ∅) _ (measure_empty)
    intro ω he
    exact (he.2.1 0 ⟨le_rfl,Nat.zero_le _⟩ hz).elim
  exact setLIntegral_eq_zero (mA.inter measurableSet_ball) fun z hz => h z hz.2

namespace ProtectedPolicy

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {cfg : Ω → Configuration d}

/-- The unbuffered escape-capacity estimate with absolute constants in
physical coordinates. The union includes a stop at any intermediate
radius, and the trial process can continue beyond that stop. -/
theorem unbuffered_capacity_bound (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) (π : ProtectedPolicy d (ball o R) E)
    (ν : Measure E) [IsProbabilityMeasure ν] {U : Set (Space d)} (mU : MeasurableSet U)
    (x : Space d) (s : ℝ) {m H : ℕ} (hmH : m < H/2) (evenH : Even H)
    (K : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    let L := 1+Real.log (2+volume.real (ball x (2*s)))
    (ν.prod μ) {v | ∃ (n : ℕ) (l : ℝ), protectedCount (π.queryTrace v.1 (cfg v.2)) n U ≤ K ∧
      l ∈ Icc 0 ((π.queryTrace v.1 (cfg v.2) n).radius:ℝ) ∧
      ENNReal.ofReal (200*m*(1+(K:ℝ)/H+u)*L) <
        unbufferedEscapeCapacity μ cfg (ball o R) U x s (π.partialHistory v.1 (cfg v.2) n l) m H} ≤
      ENNReal.ofReal (6*L*Real.exp (-u)) := by
  intro L
  by_cases zero : m = 0
  · subst m
    have hz (v : E × Ω) (n : ℕ) (l : ℝ) := unbuffered_capacity_zero_lag hp (ball o R) mU x s
      (isClosed_prospectiveSweep (ball o R) (π.history v.1 (cfg v.2) n) (π.queryTrace v.1 (cfg v.2) n).center l).measurableSet H
    simp only [partialHistory] at hz ⊢
    simp [hz]
  have hm : 0 < m := Nat.pos_of_ne_zero zero
  have hH : 0 < H/2 := hm.trans hmH
  let Q := ball x (2*s)
  let V := volume.real Q
  have hv : 0 ≤ V := measureReal_nonneg
  obtain ⟨J,hJ,hJL⟩ := escape_dyadic_depth hv
  change (J:ℝ) ≤ 3*L at hJL
  let b := 16*m*(1+(((K+1)/(H/2) : ℕ):ℝ)+u)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let mark (j : ℕ) : QueryMark d E := fun n t =>
    unbufferedActive μ cfg (ball o R) U Q m H (ENNReal.ofReal (dyadic (j+1))) t.2 (π.action n t).1
  let T (j : ℕ) (v : E × Ω) (n : ℕ) := markedTotals (ball o R) (mark j) n (π.observedPast cfg n v)
  let bad (j : ℕ) := {v : E × Ω | ∃ n, protectedCount (π.queryTrace v.1 (cfg v.2)) n U ≤ K+1 ∧
    b < dyadic (j+1)*(1+(T j v n).2+(T j v n).1)}
  have prob j : (ν.prod μ) (bad j) ≤ 2*ENNReal.ofReal (Real.exp (-u)) :=
    π.unbuffered_discovery_level_bound hp hc hd o R ν mU measurableSet_ball hm hH (dyadic_pos _)
      ((dyadic_antitone (Nat.zero_le (j+1))).trans_eq (by simp [dyadic])) hu (K+1)
  let A := 1+(K:ℝ)/H+u
  have hA : 1 ≤ A := by dsimp [A]; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) H)]
  have hL : 1 ≤ L := by
    change 1 ≤ 1+Real.log (2+V)
    linarith [Real.log_nonneg (show 1 ≤ 2+V by linarith)]
  have hb' : b ≤ 32*m*A := escape_spend_rounding_bound hH evenH K m hu
  have thresh : dyadic J*V+2*J*b ≤ 200*m*A*L := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hcst : 1 ≤ (m:ℝ)*A*L := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm' hA) hL
    have hmul := mul_le_mul hJL hb' hb (by linarith : 0 ≤ 3*L)
    nlinarith
  apply le_trans (measure_mono (t := ⋃ j ∈ Finset.range J, bad j) ?_)
  · calc
      _ ≤ ∑ j ∈ Finset.range J, (ν.prod μ) (bad j) := measure_biUnion_finset_le ..
      _ ≤ ∑ _j ∈ Finset.range J, 2*ENNReal.ofReal (Real.exp (-u)) := Finset.sum_le_sum (fun j _ => prob j)
      _ = ENNReal.ofReal ((J:ℝ)*(2*Real.exp (-u))) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hJL (Real.exp_pos (-u)).le])
  · rintro v ⟨n,l,hspent,hl,hex⟩
    by_contra hout
    have hD : volume (frontier (ball o R)) = 0 := by
      let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
      exact measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _)
    let F := π.partialHistory v.1 (cfg v.2) n l
    have mf : MeasurableSet F := (isClosed_prospectiveSweep ..).measurableSet
    have levels (j : ℕ) (hj : j < J) : volume (unbufferedLevel μ cfg (ball o R) U Q F m H (ENNReal.ofReal (dyadic (j+1)))) ≤
        ENNReal.ofReal (b/dyadic (j+1)) := by
      have outside : v ∉ bad j := fun h => hout (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,h⟩⟩)
      have next := (protectedCount_succ_le (π.queryTrace v.1 (cfg v.2)) U n).trans (Nat.add_le_add_right hspent 1)
      have bound : dyadic (j+1)*(1+(T j v (n+1)).2+(T j v (n+1)).1) ≤ b := le_of_not_gt fun h => outside ⟨n+1,next,h⟩
      apply (π.partial_unbuffered_level_le_active μ cfg isBounded_ball hD U Q m H _ v.1 (cfg v.2) n hl.2).trans
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (dyadic_pos _)).mpr
      change (T j v (n+1)).1*dyadic (j+1) ≤ b
      exact (by nlinarith [mul_nonneg (dyadic_pos (j+1)).le (Nat.cast_nonneg (α := ℝ) (T j v (n+1)).2),dyadic_pos (j+1)])
    exact hex.not_ge ((unbuffered_capacity_of_levels hp hc (ball o R) mU x s F mf m H J hb levels).trans
      (ENNReal.ofReal_le_ofReal thresh))

end ProtectedPolicy
end Capacity.Paper62
