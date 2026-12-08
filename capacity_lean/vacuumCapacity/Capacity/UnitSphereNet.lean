import Capacity.RotationalSubgaussian
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Data.Nat.Find

/-! An explicit 5^d spherical net and its projection consequence. -/

noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace Classical

namespace Capacity

theorem exists_radius_two_net (d : ℕ) :
    ∃ s : Finset (Space d), s.card ≤ 5 ^ d ∧
      (∀ c ∈ s, ‖c‖ = 2) ∧ (∀ y : Space d, ‖y‖ = 2 → ∃ c ∈ s, ‖y - c‖ < 1) := by
  let P (k : ℕ) := ∃ s : Finset (Space d), s.card = k ∧
    (∀ c ∈ s, ‖c‖ = 2) ∧ (∀ c ∈ s, ∀ b ∈ s, c ≠ b → 1 ≤ ‖c - b‖)
  have hzero : P 0 := ⟨∅, by simp, by simp, by simp⟩
  have hbound {k : ℕ} (hk : P k) : k ≤ 5 ^ d := by
    obtain ⟨s, rfl, hs, hsep⟩ := hk
    simpa [Space] using
      Besicovitch.card_le_of_separated s (fun c hc => (hs c hc).le) hsep
  obtain ⟨s, hcard, hs, hsep⟩ := Nat.findGreatest_spec (Nat.zero_le (5 ^ d)) hzero
  refine ⟨s, hbound ⟨s, rfl, hs, hsep⟩, hs, ?_⟩
  intro y hy
  by_contra! hfar
  have hnot : y ∉ s := by
    intro hys
    have := hfar y hys
    norm_num at this
  have hnew : P (s.card + 1) := by
    refine ⟨insert y s, Finset.card_insert_of_notMem hnot, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hy
      · exact hs c hc
    · intro c hc b hb hcb
      rcases Finset.mem_insert.mp hc with hcy | hcs
      · subst c
        rcases Finset.mem_insert.mp hb with hby | hbs
        · exact (hcb hby.symm).elim
        · exact hfar b hbs
      · rcases Finset.mem_insert.mp hb with hby | hbs
        · subst b
          simpa only [norm_sub_rev] using hfar c hcs
        · exact hsep c hcs b hbs hcb
  have hh := Nat.le_findGreatest (hbound hnew) hnew
  omega

theorem exists_unit_projection_net (d : ℕ) :
    ∃ s : Finset (Space d), s.card ≤ 5 ^ d ∧ (∀ e ∈ s, ‖e‖ = 1) ∧
      ∀ y : Space d, y ≠ 0 → ∃ e ∈ s, ‖y‖ / 2 ≤ ⟪e, y⟫ := by
  obtain ⟨s, hs, hnorm, hcover⟩ := exists_radius_two_net d
  let f : Space d → Space d := fun c => (1 / 2 : ℝ) • c
  refine ⟨s.image f, (Finset.card_image_le).trans hs, ?_, ?_⟩
  · intro e he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    simp [f, norm_smul, hnorm c hc]
  · intro y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let v := (2 / ‖y‖) • y
    have hv : ‖v‖ = 2 := by
      rw [show v = (2 / ‖y‖) • y from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 2 / ‖y‖), div_mul_cancel₀ _ hny.ne']
    obtain ⟨c, hc, hdist⟩ := hcover v hv
    refine ⟨f c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
    have hcs := real_inner_le_norm (v - c) y
    have hiv : ⟪v, y⟫ = 2 * ‖y‖ := by
      rw [show v = (2 / ‖y‖) • y from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    rw [inner_sub_left, hiv] at hcs
    have hb := mul_le_mul_of_nonneg_right hdist.le hny.le
    change ‖y‖ / 2 ≤ ⟪(1 / 2 : ℝ) • c, y⟫
    rw [real_inner_smul_left]
    linarith

end Capacity
