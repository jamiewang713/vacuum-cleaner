import Paper62.BufferedCutGeometry
import Paper62.LastExitCut

/-! Measurable last-exit cells and entrance tests of Section 6.1. -/
noncomputable section
open MeasureTheory Set Metric
namespace Capacity.Paper62

theorem measurable_search_within {d : ℕ} {X : Type*} [MeasurableSpace X]
    {a b : X → Space d} (ma : Measurable a) (mb : Measurable b) (D : Set (Space d)) :
    MeasurableSet {w | ball (a w) (dist (a w) (b w)) ⊆ D} := by
  let p (w : X) (i : ℕ) := if i=0 then a w else b w
  have mp : Measurable p := measurable_pi_lambda _ fun i => by by_cases hi : i=0 <;> simp [p,hi,ma,mb]
  have h := (measurableSet_capacityEscapeEvent D MeasurableSet.univ MeasurableSet.empty MeasurableSet.empty 2 1).preimage mp
  convert h using 1
  ext w
  simp [p,capacityEscapeEvent]

def bufferedSeedEntrance {d : ℕ} (D : Set (Space d)) (y : Space d) (s : ℝ) (b : ℕ) : Set (Path d) :=
  {Z | Z b ∈ ball y (s/3) ∧ ∀ k < b, Z (k+1) ∈ ball y (s-6) ∧
    ball (Z k) (dist (Z k) (Z (k+1))) ⊆ D ∩ (cthickening 5 Dᶜ)ᶜ}

theorem measurableSet_bufferedSeedEntrance {d : ℕ} (D : Set (Space d)) (y : Space d) (s : ℝ) (b : ℕ) :
    MeasurableSet (bufferedSeedEntrance D y s b) := by
  unfold bufferedSeedEntrance
  simp only [ofPred_and,ofPred_forall]
  exact (measurableSet_ball.preimage (measurable_pi_apply b)).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (measurableSet_ball.preimage (measurable_pi_apply (k+1))).inter (measurable_search_within (X:=Path d) (d:=d) (a:=fun v => v k) (b:=fun v => v (k+1)) (measurable_pi_apply k) (measurable_pi_apply (k+1)) _))

theorem frozen_seed_entrance {d : ℕ} (D : Set (Space d)) (y : Space d) (s : ℝ) (b : ℕ) (Z : Path d) :
    freezePath b Z ∈ bufferedSeedEntrance D y s b ↔ Z ∈ bufferedSeedEntrance D y s b := by
  have frozen (k : ℕ) (hk : k ≤ b) : freezePath b Z k = Z k := by simp [freezePath,min_eq_left hk]
  change (_ ∧ ∀ k < b, _ ∧ _) ↔ (_ ∧ ∀ k < b, _ ∧ _)
  rw [frozen b le_rfl]
  apply and_congr_right; intro _
  apply forall_congr'; intro k; apply forall_congr'; intro hk
  rw [frozen k hk.le,frozen (k+1) hk]

def bufferedLastCut {d : ℕ} (D U Q A cell : Set (Space d)) (ℓ : ℝ) (e : ℕ → ℝ)
    (t tstar b m H : ℕ) : Set (Path d) :=
  {V | V t ∈ cell ∧ V t ∈ cthickening ℓ A ∧ (∀ i ∈ Ioc t (tstar+H), V i ∉ cthickening ℓ A) ∧
    ∀ j : ℕ, 0 < j → j ≤ H-b →
      V (t+j) ∉ cthickening (5+e j) A ∧
      ball (V (t+(j-1))) (dist (V (t+(j-1))) (V (t+j))) ⊆ (cthickening (5+3*e j) Dᶜ)ᶜ ∧
      (m ≤ b+j → V (t+j) ∉ cthickening (5+e j) Q) ∧
      (H/2 ≤ b+j → V (t+j) ∉ cthickening (5+e j) Uᶜ)}

theorem measurableSet_bufferedLastCut {d : ℕ} (D U Q A : Set (Space d)) {cell : Set (Space d)}
    (mc : MeasurableSet cell) (ℓ : ℝ) (e : ℕ → ℝ) (t tstar b m H : ℕ) :
    MeasurableSet (bufferedLastCut D U Q A cell ℓ e t tstar b m H) := by
  unfold bufferedLastCut
  simp only [ofPred_and,ofPred_forall]
  apply (mc.preimage (measurable_pi_apply t)).inter
  apply (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply t)).inter
  apply (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply i)).compl).inter
  apply MeasurableSet.iInter; intro j; apply MeasurableSet.iInter; intro _; apply MeasurableSet.iInter; intro _
  apply (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply (t+j))).compl.inter
  apply (measurable_search_within (X:=Path d) (d:=d) (a:=fun v => v (t+(j-1))) (b:=fun v => v (t+j)) (measurable_pi_apply (t+(j-1))) (measurable_pi_apply (t+j)) _).inter
  exact (MeasurableSet.iInter fun _ => (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply (t+j))).compl).inter
    (MeasurableSet.iInter fun _ => (isClosed_cthickening.measurableSet.preimage (measurable_pi_apply (t+j))).compl)

theorem bufferedLastCut_pairwise {d : ℕ} {ι : Type*} (D U Q A : Set (Space d)) (cell : ι → Set (Space d))
    (ℓ : ℝ) (e : ℕ → ℝ) (tstar m H : ℕ) (b : ι → ℕ) {T : Set ℕ} {Y : Set ι}
    (time : ∀ t ∈ T, t ≤ tstar) (cells : Y.PairwiseDisjoint cell) :
    (T ×ˢ Y).PairwiseDisjoint (fun p => bufferedLastCut D U Q A (cell p.2) ℓ e p.1 tstar (b p.2) m H) := by
  intro i hi j hj different
  apply Set.disjoint_left.mpr
  intro V first second
  rcases lt_trichotomy i.1 j.1 with lt | eq | gt
  · exact first.2.2.1 j.1 ⟨lt,(time j.1 hj.1).trans (Nat.le_add_right ..)⟩ second.2.1
  · have unequal : i.2 ≠ j.2 := fun h => different (Prod.ext eq h)
    exact Set.disjoint_left.mp (cells hi.2 hj.2 unequal) (eq ▸ first.1) second.1
  · exact second.2.2.1 i.1 ⟨gt,(time i.1 hi.1).trans (Nat.le_add_right ..)⟩ first.2.1

end Capacity.Paper62
