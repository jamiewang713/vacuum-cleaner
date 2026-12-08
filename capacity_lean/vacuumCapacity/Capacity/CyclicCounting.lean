import Capacity.CyclicPartialSums

/-! Quantitative cyclic counting. A positive total score produces at least
total / maximum-increment good rotations, not merely one rotation. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical Fin.NatCast

namespace Capacity

def cyclicMinimum {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  (Finset.range (n + 1)).inf' ⟨0, by simp⟩
    (fun k => finitePartialSum (cyclicShift j x) k)

theorem cyclicMinimum_le {n : ℕ} (x : Fin n → ℝ) (j : Fin n)
    {k : ℕ} (hk : k ≤ n) :
    cyclicMinimum x j ≤ finitePartialSum (cyclicShift j x) k :=
  Finset.inf'_le _ (Finset.mem_range.mpr (by omega))

theorem cyclicMinimum_nonpos {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    cyclicMinimum x j ≤ 0 := by
  simpa [finitePartialSum] using cyclicMinimum_le x j (k := 0) (Nat.zero_le n)

theorem cyclicMinimum_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    cyclicMinimum x j = 0 ↔ ∀ k ≤ n, 0 ≤ finitePartialSum (cyclicShift j x) k := by
  constructor
  · intro h k hk
    simpa [h] using cyclicMinimum_le x j hk
  · intro h
    apply le_antisymm (cyclicMinimum_nonpos x j)
    exact Finset.le_inf' _ _ (fun k hk => h k (by simpa using hk))

theorem cyclicPartialSum_succ {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (j : Fin n) {k : ℕ} (hk : k < n) :
    finitePartialSum (cyclicShift j x) (k + 1) =
      x j + finitePartialSum (cyclicShift (j + 1) x) k := by
  rw [finitePartialSum_eq_range _ (by omega), finitePartialSum_eq_range _ (by omega)]
  rw [Finset.sum_range_succ']
  simp only [cyclicShift, Nat.cast_zero, zero_add]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [Nat.cast_add, Nat.cast_one]
  abel

theorem cyclicMinimum_attained_before_end {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (j : Fin n) (htotal : 0 ≤ finitePartialSum x n) :
    ∃ k < n, cyclicMinimum x j = finitePartialSum (cyclicShift j x) k := by
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (n + 1)) ⟨0, by simp⟩
    (fun k => finitePartialSum (cyclicShift j x) k)
  change cyclicMinimum x j = _ at heq
  have hkn : k ≤ n := by simpa using hk
  by_cases hlt : k < n
  · exact ⟨k, hlt, heq⟩
  · have he : k = n := by omega
    subst k
    rw [cyclicShift_total] at heq
    have hz : cyclicMinimum x j = 0 := le_antisymm (cyclicMinimum_nonpos x j)
      (by rw [heq]; exact htotal)
    exact ⟨0, NeZero.pos n, by simpa [finitePartialSum] using hz⟩

theorem cyclicMinimum_recursion {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (j : Fin n) (htotal : 0 ≤ finitePartialSum x n) :
    cyclicMinimum x j = min 0 (x j + cyclicMinimum x (j + 1)) := by
  apply le_antisymm
  · apply le_min (cyclicMinimum_nonpos x j)
    obtain ⟨k, hk, heq⟩ := cyclicMinimum_attained_before_end x (j + 1) htotal
    rw [heq, ← cyclicPartialSum_succ x j hk]
    exact cyclicMinimum_le x j (by omega)
  · apply Finset.le_inf'
    intro k hk
    have hkn : k ≤ n := by simpa using hk
    cases k with
    | zero => simpa [finitePartialSum] using min_le_left (0 : ℝ) _
    | succ k =>
      rw [cyclicPartialSum_succ x j (by omega)]
      exact (min_le_right _ _).trans
        (add_le_add le_rfl (cyclicMinimum_le x (j + 1) (k := k) (by omega)))

def cyclicGoodIndices {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∀ k ≤ n, 0 ≤ finitePartialSum (cyclicShift j x) k

/-- Real-increment version of the quantitative cycle lemma. -/
theorem total_le_max_mul_cyclicGood_card {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (htotal : 0 ≤ finitePartialSum x n)
    {M : ℝ} (hM : ∀ i, x i ≤ M) :
    finitePartialSum x n ≤ M * (cyclicGoodIndices x).card := by
  let p := cyclicMinimum x
  have hstep (j : Fin n) :
      x j + p (j + 1) - p j ≤
        if j ∈ cyclicGoodIndices x then M else 0 := by
    have hp := cyclicMinimum_recursion x j htotal
    have hpn := cyclicMinimum_nonpos x (j + 1)
    by_cases hj : j ∈ cyclicGoodIndices x
    · have hz : p j = 0 := (cyclicMinimum_eq_zero_iff x j).mpr
        ((Finset.mem_filter.mp hj).2)
      simp only [if_pos hj, hz, sub_zero]
      exact (add_le_of_nonpos_right hpn).trans (hM j)
    · have hz : cyclicMinimum x j ≠ 0 := by
        intro hz
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (cyclicMinimum_eq_zero_iff x j).mp hz⟩)
      have hn : x j + cyclicMinimum x (j + 1) < 0 := by
        by_contra hc
        rw [min_eq_left (le_of_not_gt hc)] at hp
        exact hz hp
      rw [min_eq_right hn.le] at hp
      simp only [if_neg hj]
      dsimp [p]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hstep j)
  have hperm : ∑ j : Fin n, p (j + 1) = ∑ j : Fin n, p j :=
    Equiv.sum_comp (Equiv.addRight 1) p
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hperm] at hsum
  have hright : (∑ j : Fin n, if j ∈ cyclicGoodIndices x then M else 0) =
      M * (cyclicGoodIndices x).card := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [hright, add_sub_cancel_right] at hsum
  simpa [finitePartialSum_eq_sum x le_rfl] using hsum

def boundedCyclicEndpoint {E : Type*} (f : E → ℝ) (n : ℕ) (b M : ℝ) :
    Set (Fin n → E) :=
  {x | (∀ i, f (x i) ≤ M) ∧ b ≤ finitePartialSum (fun i => f (x i)) n}

theorem measurableSet_boundedCyclicEndpoint {E : Type*} [MeasurableSpace E]
    {f : E → ℝ} (hf : Measurable f) (n : ℕ) (b M : ℝ) :
    MeasurableSet (boundedCyclicEndpoint f n b M) := by
  unfold boundedCyclicEndpoint
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i =>
    measurableSet_le (hf.comp (measurable_pi_apply i)) measurable_const).inter
    (measurableSet_le measurable_const ((measurable_finitePartialSum n n).comp
      (measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i)))))

/-- The iid quantitative ballot bound, proved by integrating the number of
good rotations. The endpoint probability on the left is its actual value. -/
theorem iid_cyclic_counting_lower {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} (hf : Measurable f)
    {n : ℕ} [NeZero n] {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) :
    ENNReal.ofReal b * (Measure.pi (fun _ : Fin n => ν))
        (boundedCyclicEndpoint f n b M) ≤
      ENNReal.ofReal M * n *
        (Measure.pi (fun _ : Fin n => ν)) (cyclicGood f n b) := by
  let P := Measure.pi (fun _ : Fin n => ν)
  let A := boundedCyclicEndpoint f n b M
  let G := cyclicGood f n b
  let Q (j : Fin n) := (cyclicShift j) ⁻¹' G
  have hA : MeasurableSet A := measurableSet_boundedCyclicEndpoint hf n b M
  have hG : MeasurableSet G := measurableSet_cyclicGood hf n b
  have hQ (j : Fin n) : MeasurableSet (Q j) :=
    hG.preimage (iid_cyclicShift_measurePreserving ν j).measurable
  have hpoint (x : Fin n → E) :
      A.indicator (fun _ => ENNReal.ofReal b) x ≤
        ENNReal.ofReal M * ∑ j : Fin n, (Q j).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have ht : b ≤ finitePartialSum (fun i => f (x i)) n := hx.2
      have hc := ht.trans (total_le_max_mul_cyclicGood_card
        (fun i => f (x i)) (hb.trans ht) hx.1)
      have hiff (j : Fin n) : x ∈ Q j ↔
          j ∈ cyclicGoodIndices (fun i => f (x i)) := by
        have htj : b ≤ finitePartialSum (fun i => f (cyclicShift j x i)) n := by
          change b ≤ finitePartialSum (cyclicShift j (fun i => f (x i))) n
          rwa [cyclicShift_total]
        simp only [Q, G, cyclicGood, Set.mem_preimage, Set.mem_ofPred_eq,
          cyclicGoodIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, htj⟩⟩
      have hsum : (∑ j : Fin n, (Q j).indicator (fun _ => (1 : ℝ≥0∞)) x) =
          (cyclicGoodIndices (fun i => f (x i))).card := by
        simp only [Set.indicator_apply, hiff, Finset.sum_boole]
        simp
      rw [hsum]
      simpa [ENNReal.ofReal_mul hM] using ENNReal.ofReal_le_ofReal hc
    · simp only [indicator_of_notMem hx]
      positivity
  have hqm : ∀ j : Fin n, Measurable ((Q j).indicator (fun _ => (1 : ℝ≥0∞))) :=
    fun j => measurable_const.indicator (hQ j)
  calc
    _ = ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal b) x ∂P :=
      (lintegral_indicator_const hA _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal M *
        ∑ j : Fin n, (Q j).indicator (fun _ => (1 : ℝ≥0∞)) x ∂P :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal M * ∑ j : Fin n, P (Q j) := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun j _ => hqm j))]
      rw [lintegral_finsetSum _ (fun j _ => hqm j)]
      simp only [lintegral_indicator_const (hQ _), one_mul]
    _ = ENNReal.ofReal M * ∑ _j : Fin n, P G := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact (iid_cyclicShift_measurePreserving ν j).measure_preimage hG.nullMeasurableSet
    _ = _ := by simp [P, G, mul_assoc]

end Capacity
