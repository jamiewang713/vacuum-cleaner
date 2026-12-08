import Capacity.DemonCoupling
import Mathlib.Probability.Process.Filtration

/-! The demon's growing information. Later records preserve all observations
made earlier, so the seed and finite observed records form a filtration. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem observed_nested {n m : ℕ} (hnm : n ≤ m) (r : Record d) :
    observed n (observed m r) = observed n r := by
  apply observed_eq_of_prefix_eq
  · intro k hk
    simp [observed, show k < m by omega]
  · intro k hk
    simp [observed, min_eq_left (show k ≤ m by omega)]

theorem observed_advance (S : Set (Space d)) (π : Policy d D E)
    (e : E) (r : Record d) {n m : ℕ} (hnm : n ≤ m) :
    observed n (advance S π m e r) = observed n r := by
  apply observed_eq_of_prefix_eq
  · intro k hk
    exact Function.update_of_ne (show k ≠ m by omega) _ _
  · intro k hk
    exact Function.update_of_ne (show k ≠ m + 1 by omega) _ _

theorem observed_record_le (S : Set (Space d)) (π : Policy d D E)
    (e : E) (start : Space d) {n m : ℕ} (hnm : n ≤ m) :
    observed n (record S π e start m) = observed n (record S π e start n) := by
  induction m with
  | zero =>
      have : n = 0 := by omega
      subst n
      rfl
  | succ m ih =>
      by_cases h : n = m + 1
      · subst n; rfl
      · rw [record, observed_advance S π e _ (show n ≤ m by omega)]
        exact ih (by omega)

theorem information_mono (π : Policy d D E) (start : Space d) :
    Monotone (information π start) := by
  intro n m hnm
  let f := fun p : Configuration d × E =>
    (p.2, observed m (record p.1.1 π p.2 start m))
  let g := fun p : E × Record d => (p.1, observed n p.2)
  have hg : Measurable g := measurable_fst.prodMk
    ((measurable_observed n).comp measurable_snd)
  have heq : (fun p : Configuration d × E =>
      (p.2, observed n (record p.1.1 π p.2 start n))) = g ∘ f := by
    funext p
    simp only [g, f, Function.comp_apply, observed_nested hnm,
      observed_record_le _ π _ _ hnm]
  change MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap f _
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

def filtration (π : Policy d D E) (hD : MeasurableSet D) (start : Space d) :
    Filtration ℕ (inferInstance : MeasurableSpace (Configuration d × E)) where
  seq := information π start
  mono' := information_mono π start
  le' n := (measurable_snd.prodMk
    ((measurable_observed n).comp (measurable_record π hD start n))).comap_le

theorem search_center_adapted (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    Measurable[(filtration π hD start) n]
      (fun p : Configuration d × E => center π n p.2 (record p.1.1 π p.2 start n)) :=
  center_measurable_information π hD start n

end Demon
end Capacity
