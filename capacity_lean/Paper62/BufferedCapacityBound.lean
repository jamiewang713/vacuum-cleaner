import Paper62.BufferedGridCharge
import Paper62.BufferedGridSummation

/-! Proposition 3.4(2) on the adaptive protected play, simultaneously
at every admissible query radius before the spending cutoff. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem buffered_capacity_bound (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) (π : ProtectedPolicy d (ball o R) E)
    (ν : Measure E) [IsProbabilityMeasure ν] {U : Set (Space d)} (mU : MeasurableSet U)
    (x : Space d) {r : ℝ} (hr : 1 ≤ r)
    {m H : ℕ} (hm : 0 < m) (hmH : m < H/2) (evenH : Even H) (K : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    let L := Real.log (2*r)
    (ν.prod μ) {v | ∃ (n : ℕ) (l : ℝ), protectedCount (π.queryTrace v.1 (cfg v.2)) n U ≤ K ∧
      l ∈ Icc 0 ((π.queryTrace v.1 (cfg v.2) n).radius:ℝ) ∧
      ENNReal.ofReal (Real.exp (20*d*Real.log (2*d))*m*(1+(K:ℝ)/H+u)*L) <
        bufferedEscapeCapacity μ cfg (ball o R) U x r (π.partialHistory v.1 (cfg v.2) n l) m H} ≤
      ENNReal.ofReal (Real.exp (20*d*Real.log (2*d))*L*Real.exp (-u)) := by
  intro L
  -- At bounded radii the grid cardinality alone controls the whole sum.
  by_cases small : r < 4
  · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hs : Real.sqrt (d:ℝ) ≤ d := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg d),sq_nonneg (Real.sqrt d-1)]
    have card : ((capacityGrid x r).card:ℝ) ≤ (34*d)^d := by
      apply (capacityGrid_card_le x (by linarith : 0 ≤ r)).trans
      have hr0 : 0 ≤ r := by linarith
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ r)]
    have loglo : 1/2 ≤ L := by
      have log2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      exact le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2)
        (Real.log_le_log (by norm_num) (show 2 ≤ 2*r by linarith))
    have big : (34*(d:ℝ))^d ≤ Real.exp (20*d*Real.log (2*d)) :=
      (le_mul_of_one_le_left (by positivity) (show 1 ≤ 4000*(d:ℝ)^2 by nlinarith)).trans
        (buffered_dimension_factor hd)
    have km : (1:ℝ) ≤ m := by exact_mod_cast hm
    have a : 2 ≤ 1+(K:ℝ)/H+u := by
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) H)]
    have fac : 1 ≤ (1+(K:ℝ)/H+u)*L := by
      simpa using (show (1:ℝ) ≤ 2*(1/2) by norm_num).trans
        (mul_le_mul a loglo (by norm_num) (by linarith))
    apply (measure_mono (t := ∅) ?_).trans (by simp)
    rintro v ⟨n,l,_,_,bad⟩
    exfalso
    apply bad.not_ge
    apply (buffered_capacity_of_levels hp (ball o R) U x r _ m H 0 (b := 0)
      (fun j hj => (Nat.not_lt_zero j hj).elim)).trans
    apply ENNReal.ofReal_le_ofReal
    simp only [dyadic,pow_zero,one_mul,Nat.cast_zero,mul_zero,add_zero]
    rw [mul_assoc _ (1+(K:ℝ)/H+u) L]
    exact (card.trans big).trans ((le_mul_of_one_le_right (Real.exp_pos _).le km).trans
      (le_mul_of_one_le_right (by positivity) fac))
  have hr : 4 ≤ r := le_of_not_gt small
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 4) (show 4 ≤ 2*r by linarith)
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at h
    dsimp [L]
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨J,hJ,hJL⟩ := buffered_dyadic_depth hd x hr
  change (J:ℝ) ≤ 48*(d:ℝ)^2*L at hJL
  let A := 1+(K:ℝ)/H+u
  let b := 16*m*(1+(((K+1)/(H/2) : ℕ):ℝ)+u)
  let G := (34*(d:ℝ))^d
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) H)]
  have hb' : b ≤ 32*m*A := escape_spend_rounding_bound (hm.trans hmH) evenH K m hu
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hG : 1 ≤ G := one_le_pow₀ (by linarith : (1:ℝ) ≤ 34*d)
  have hD : 4000*(d:ℝ)^2*G ≤ Real.exp (20*d*Real.log (2*d)) := buffered_dimension_factor hd
  have hP : 1 ≤ (d:ℝ)^2*G*m*A*L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd') hG) hm') hA) hL
  have hG₀ : 0 ≤ G := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hA₀ : 0 ≤ A := by linarith
  have hmul := mul_le_mul hJL (mul_le_mul_of_nonneg_left hb' hG₀)
    (mul_nonneg hG₀ hb) (show 0 ≤ 48*(d:ℝ)^2*L by positivity)
  have thresh : dyadic J*(capacityGrid x r).card + 2*J*(G*b) ≤ Real.exp (20*d*Real.log (2*d))*m*A*L := calc
    _ ≤ 4000*(d:ℝ)^2*G*m*A*L := by nlinarith only [hJ,hmul,hP]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)) hA₀) hL₀
  have fail : 2*(J:ℝ) ≤ Real.exp (20*d*Real.log (2*d))*L := calc
    _ ≤ 4000*(d:ℝ)^2*G*L := by
      nlinarith only [hJL,mul_le_mul_of_nonneg_right hG (mul_nonneg (sq_nonneg (d:ℝ)) hL₀),
        mul_nonneg (sq_nonneg (d:ℝ)) hL₀]
    _ ≤ _ := mul_le_mul_of_nonneg_right hD hL₀
  let mark (j : ℕ) : QueryMark d E := fun n t =>
    bufferedActive μ cfg (ball o R) U x r m H (ENNReal.ofReal (dyadic (j+1))) t.2 (π.action n t).1
  let T (j : ℕ) (v : E × Ω) (n : ℕ) := markedTotals (ball o R) (mark j) n (π.observedPast cfg n v)
  let bad (j : ℕ) := {v : E × Ω | ∃ n, protectedCount (π.queryTrace v.1 (cfg v.2)) n U ≤ K+1 ∧
    b < dyadic (j+1)*(1+(T j v n).2+(T j v n).1)}
  have prob j : (ν.prod μ) (bad j) ≤ 2*ENNReal.ofReal (Real.exp (-u)) :=
    π.buffered_discovery_level_bound hp hc hd o R ν mU x (by linarith : 4 ≤ r) hm (hm.trans hmH)
      (dyadic_pos (j+1)) ((dyadic_antitone (Nat.zero_le (j+1))).trans_eq (by simp [dyadic])) hu (K+1)
  apply le_trans (measure_mono (t := ⋃ j ∈ Finset.range J, bad j) ?_)
  · calc
      _ ≤ ∑ j ∈ Finset.range J, (ν.prod μ) (bad j) := measure_biUnion_finset_le ..
      _ ≤ ∑ _j ∈ Finset.range J, 2*ENNReal.ofReal (Real.exp (-u)) := Finset.sum_le_sum (fun j _ => prob j)
      _ = ENNReal.ofReal ((J:ℝ)*(2*Real.exp (-u))) := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_right fail (Real.exp_pos (-u)).le])
  · rintro v ⟨n,l,hspent,hl,hex⟩
    by_contra hout
    let F := π.partialHistory v.1 (cfg v.2) n l
    apply hex.not_ge
    apply (buffered_capacity_of_levels hp (ball o R) U x r F m H J (b := G*b) ?_).trans
      (ENNReal.ofReal_le_ofReal thresh)
    intro j hj
    have outside : v ∉ bad j := fun h => hout (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,h⟩⟩)
    have next := (protectedCount_succ_le (π.queryTrace v.1 (cfg v.2)) U n).trans (Nat.add_le_add_right hspent 1)
    exact π.buffered_level_card_le μ cfg hd isBounded_ball U x r hp mU m H (by omega) (dyadic_pos (j+1)) v.1 (cfg v.2) n hl.2
      (le_of_not_gt (fun h => outside ⟨n+1,next,h⟩))

end Capacity.Paper62.ProtectedPolicy
