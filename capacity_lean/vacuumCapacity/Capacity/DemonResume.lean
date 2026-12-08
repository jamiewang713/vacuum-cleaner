import Capacity.DemonPoissonRestart
import Capacity.DemonFiltration

/-! Resume the demon from a recorded history, preserving its global search
clock and all swept balls. Agreement of observed records and remaining dust
is sufficient for agreement of every subsequent observed record. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def resumeRecord (S : Set (Space d)) (π : Policy d D E) (e : E)
    (n : ℕ) (r : Record d) : ℕ → Record d
  | 0 => r
  | k + 1 => advance S π (n + k) e (resumeRecord S π e n r k)

def resumePath (S : Set (Space d)) (π : Policy d D E) (e : E)
    (n : ℕ) (r : Record d) : Path d :=
  fun k => (resumeRecord S π e n r k).2 (n + k)

theorem resumeRecord_actual (S : Set (Space d)) (π : Policy d D E)
    (e : E) (start : Space d) (n k : ℕ) :
    resumeRecord S π e n (record S π e start n) k = record S π e start (n + k) := by
  induction k with
  | zero => simp [resumeRecord]
  | succ k ih => rw [resumeRecord, ih, Nat.add_succ, record]

theorem resumePath_actual (S : Set (Space d)) (π : Policy d D E)
    (e : E) (start : Space d) (n : ℕ) :
    resumePath S π e n (record S π e start n) = fun k => path S π e start (n + k) := by
  funext k
  simp only [resumePath, resumeRecord_actual, path]

theorem center_eq_of_observed_eq (π : Policy d D E) (e : E) {n : ℕ} {r s : Record d}
    (h : observed n r = observed n s) : center π n e r = center π n e s := by
  rw [← center_observed π n e r, h, center_observed]

theorem advance_history (S : Set (Space d)) (π : Policy d D E)
    (e : E) (n : ℕ) (r : Record d) :
    history (advance S π n e r) (n + 1) = history r n ∪
      ({next S π n e r} ∪ ({center π n e r} ∪
        ball (center π n e r) (dist (center π n e r) (next S π n e r)))) := by
  rw [history, advance_history_prefix]
  simp only [advance, Function.update_self]

theorem advance_observed_congr (π : Policy d D E) (e : E) {n : ℕ}
    {S T : Set (Space d)} {r s : Record d}
    (ho : observed n r = observed n s)
    (hf : S \ history r n = T \ history s n) :
    observed (n + 1) (advance S π n e r) = observed (n + 1) (advance T π n e s) := by
  have hc := center_eq_of_observed_eq π e ho
  have hn : next S π n e r = next T π n e s := by simp only [next, hf, hc]
  apply observed_eq_of_prefix_eq
  · intro k hk
    by_cases hkn : k = n
    · subst k
      simpa only [advance, Function.update_self] using hc
    · have heq := congrArg (fun v : Record d => v.1 k) ho
      simpa only [observed, show k < n by omega, if_true, advance,
        Function.update_of_ne hkn] using heq
  · intro k hk
    by_cases hkn : k = n + 1
    · subst k
      simpa only [advance, Function.update_self] using hn
    · have heq := congrArg (fun v : Record d => v.2 k) ho
      simpa only [observed, min_eq_left (show k ≤ n by omega), advance,
        Function.update_of_ne hkn] using heq

theorem resume_state_congr (π : Policy d D E) (e : E) {n : ℕ}
    {S T : Set (Space d)} {r s : Record d}
    (ho : observed n r = observed n s)
    (hf : S \ history r n = T \ history s n) (k : ℕ) :
    observed (n + k) (resumeRecord S π e n r k) =
      observed (n + k) (resumeRecord T π e n s k) ∧
    S \ history (resumeRecord S π e n r k) (n + k) =
      T \ history (resumeRecord T π e n s k) (n + k) := by
  induction k with
  | zero => simpa only [resumeRecord, Nat.add_zero] using And.intro ho hf
  | succ k ih =>
      have hc := center_eq_of_observed_eq π e ih.1
      have hn : next S π (n + k) e (resumeRecord S π e n r k) =
          next T π (n + k) e (resumeRecord T π e n s k) := by
        simp only [next, ih.2, hc]
      constructor
      · simpa only [resumeRecord, Nat.add_succ] using advance_observed_congr π e ih.1 ih.2
      · simp only [resumeRecord, Nat.add_succ, advance_history, hn, hc]
        ext z
        have h := Set.ext_iff.mp ih.2 z
        simp only [mem_sdiff, mem_union] at h ⊢
        tauto

theorem resumePath_congr (π : Policy d D E) (e : E) {n : ℕ}
    {S T : Set (Space d)} {r s : Record d}
    (ho : observed n r = observed n s)
    (hf : S \ history r n = T \ history s n) :
    resumePath S π e n r = resumePath T π e n s := by
  funext k
  have h := congrArg (fun v : Record d => v.2 (n + k)) (resume_state_congr π e ho hf k).1
  simpa only [observed_endpoint, resumePath] using h

theorem measurable_resumeRecord (π : Policy d D E) (hD : MeasurableSet D) (n k : ℕ) :
    Measurable (fun p : Configuration d × (E × Record d) =>
      resumeRecord p.1.1 π p.2.1 n p.2.2 k) := by
  induction k with
  | zero => exact measurable_snd.comp measurable_snd
  | succ k ih =>
      exact (measurable_advance π hD (n + k)).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ih))

theorem measurable_resumePath (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : Configuration d × (E × Record d) =>
      resumePath p.1.1 π p.2.1 n p.2.2) :=
  measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply (n + k)).comp measurable_snd).comp
      (measurable_resumeRecord π hD n k))

theorem resumePath_exterior_eq (π : Policy d D E) (e : E) (start : Space d)
    (q : Configuration d) (n : ℕ)
    (hb : q.1 \ closure (swept q.1 π e start n) = q.1 \ swept q.1 π e start n) :
    resumePath (exteriorConfiguration n (observedRecord π e start n q) q).1
      π e n (observedRecord π e start n q) =
        fun k => path q.1 π e start (n + k) := by
  rw [← resumePath_actual]
  apply resumePath_congr
  · exact observed_idempotent n _
  · have hh : history (observedRecord π e start n q) n = swept q.1 π e start n :=
      history_observed n _
    change (q.1 ∩ (closure (history (observedRecord π e start n q) n))ᶜ) \
      history (observedRecord π e start n q) n = q.1 \ swept q.1 π e start n
    rw [hh, ← sdiff_eq, hb]
    simp only [sdiff_sdiff_left, sup_idem]

end Demon
end Capacity
