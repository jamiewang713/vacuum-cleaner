import Capacity.MarkedRadialThreshold

/-! A measurable first radius attaining a prescribed continuous monotone
volume level. Invalid levels use radius zero; all attainment statements
explicitly require a positive reachable level. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace Capacity

def radialLevelReachable (f : ℝ → ℝ) (b : ℝ) : Prop :=
  0 < b ∧ ∃ n : ℕ, b ≤ f n

def radialLevelRadius (f : ℝ → ℝ) (b : ℝ) : ℝ :=
  if radialLevelReachable f b then sInf {a : ℝ | 0 ≤ a ∧ b ≤ f a} else 0

theorem radialLevelRadius_isLeast {f : ℝ → ℝ} {b : ℝ}
    (hf : Continuous f) (hb : radialLevelReachable f b) :
    IsLeast {a : ℝ | 0 ≤ a ∧ b ≤ f a} (radialLevelRadius f b) := by
  have hclosed : IsClosed {a : ℝ | 0 ≤ a ∧ b ≤ f a} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hf)
  obtain ⟨n, hn⟩ := hb.2
  have hne : {a : ℝ | 0 ≤ a ∧ b ≤ f a}.Nonempty := ⟨n, Nat.cast_nonneg n, hn⟩
  have hbelow : BddBelow {a : ℝ | 0 ≤ a ∧ b ≤ f a} := ⟨0, fun _ h => h.1⟩
  simpa only [radialLevelRadius, if_pos hb] using hclosed.isLeast_csInf hne hbelow

theorem radialLevelRadius_le_iff {f : ℝ → ℝ} {b a : ℝ}
    (hf : Continuous f) (hmono : Monotone f) (hb : radialLevelReachable f b) :
    radialLevelRadius f b ≤ a ↔ 0 ≤ a ∧ b ≤ f a := by
  have hs := radialLevelRadius_isLeast hf hb
  exact ⟨fun h => ⟨hs.1.1.trans h, hs.1.2.trans (hmono h)⟩, fun h => hs.2 h⟩

theorem radialLevelRadius_value {f : ℝ → ℝ} {b : ℝ}
    (hf : Continuous f) (hzero : f 0 = 0) (hb : radialLevelReachable f b) :
    f (radialLevelRadius f b) = b := by
  have hs := radialLevelRadius_isLeast hf hb
  have ht : b ∈ Icc (f 0) (f (radialLevelRadius f b)) := by
    rw [hzero]
    exact ⟨hb.1.le, hs.1.2⟩
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc hs.1.1 hf.continuousOn ht
  have heq : a = radialLevelRadius f b := le_antisymm ha.2 (hs.2 ⟨ha.1, hfa.ge⟩)
  rwa [heq] at hfa

theorem radialLevelRadius_pos {f : ℝ → ℝ} {b : ℝ}
    (hf : Continuous f) (hzero : f 0 = 0) (hb : radialLevelReachable f b) :
    0 < radialLevelRadius f b := by
  have hn := (radialLevelRadius_isLeast hf hb).1.1
  have hv := radialLevelRadius_value hf hzero hb
  by_contra h
  have heq : radialLevelRadius f b = 0 := le_antisymm (le_of_not_gt h) hn
  rw [heq, hzero] at hv
  linarith [hb.1]

theorem measurableSet_radialLevelReachable {X : Type*} [MeasurableSpace X]
    {f : X → ℝ → ℝ} {b : X → ℝ}
    (hf : ∀ a, Measurable (fun x => f x a)) (hb : Measurable b) :
    MeasurableSet {x | radialLevelReachable (f x) (b x)} := by
  have heq : {x : X | radialLevelReachable (f x) (b x)} =
      {x | 0 < b x} ∩ ⋃ n : ℕ, {x | b x ≤ f x n} := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq, radialLevelReachable]
  rw [heq]
  exact (measurableSet_lt measurable_const hb).inter
    (MeasurableSet.iUnion (fun n : ℕ => measurableSet_le hb (hf n)))

theorem measurable_radialLevelRadius {X : Type*} [MeasurableSpace X]
    {f : X → ℝ → ℝ} {b : X → ℝ}
    (hf : ∀ a, Measurable (fun x => f x a)) (hb : Measurable b)
    (hcont : ∀ x, Continuous (f x)) (hmono : ∀ x, Monotone (f x)) :
    Measurable (fun x => radialLevelRadius (f x) (b x)) := by
  apply measurable_of_Iic
  intro a
  have hvalid := measurableSet_radialLevelReachable hf hb
  have heq : (fun x => radialLevelRadius (f x) (b x)) ⁻¹' Iic a =
      ({x | radialLevelReachable (f x) (b x)} ∩ {x | 0 ≤ a ∧ b x ≤ f x a}) ∪
      ({x | radialLevelReachable (f x) (b x)}ᶜ ∩ {x : X | 0 ≤ a}) := by
    ext x
    by_cases hx : radialLevelReachable (f x) (b x)
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff, hx, true_and, not_true_eq_false, false_and, or_false]
      exact radialLevelRadius_le_iff (hcont x) (hmono x) hx
    · simp [radialLevelRadius, hx]
  rw [heq]
  have hconst : MeasurableSet {x : X | 0 ≤ a} := by
    by_cases ha : 0 ≤ a <;> simp [ha]
  exact (hvalid.inter (hconst.inter (measurableSet_le hb (hf a)))).union
    (hvalid.compl.inter hconst)

end Capacity
