import Capacity.CouplingWaitingGaps
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Deterministic concatenation bookkeeping with an explicit jump bound.
Agreement intervals cost no discrepancy. Each waiting interval costs its
length times the jump bound, including the first disagreeing step. -/

noncomputable section
open Set
open scoped Classical

namespace Capacity

theorem dist_le_steps_mul {V : Type*} [PseudoMetricSpace V] (e : ℕ → V)
    {K : ℝ} {T s t : ℕ} (hstep : ∀ k < T, dist (e k) (e (k + 1)) ≤ K)
    (hst : s ≤ t) (htT : t ≤ T) : dist (e t) (e s) ≤ ((t - s : ℕ) : ℝ) * K := by
  have h := dist_le_Ico_sum_of_dist_le (f := e) (d := fun _ => K) hst
    (fun _ hk => hstep _ (hk.trans_le htT))
  simpa [dist_comm] using h

theorem couplingAttemptTime_constant_before {Ξ V : Type*}
    (G : ℕ → Set Ξ) (F : ℕ → ℕ → Set Ξ) (start : Ξ → WithTop ℕ) (p : Ξ)
    (e : ℕ → V) (hconst : ∀ s t, s ≤ t → p ∉ F s t → e t = e s)
    (i : ℕ) {s t : ℕ} (hs : couplingAttemptTime G F start i p = s) (hst : s ≤ t)
    (ht : (t : WithTop ℕ) < firstDisagreementTime F (couplingAttemptTime G F start i) p) :
    e t = e s := by
  by_cases heq : s = t
  · rw [heq]
  · apply hconst s t hst
    intro hf
    exact (not_le_of_gt ht) (firstDisagreementTime_le_of_mem F _ p hs (lt_of_le_of_ne hst heq) hf)

theorem couplingAttemptTime_pos {Ξ : Type*} (G : ℕ → Set Ξ) (F : ℕ → ℕ → Set Ξ)
    (start : Ξ → WithTop ℕ) (p : Ξ) (i : ℕ) {s : ℕ}
    (hs : couplingAttemptTime G F start i p = s) : 0 < s := by
  have hpos : (0 : WithTop ℕ) < s := by
    cases i with
    | zero => exact zero_le.trans_lt (nextGoodTime_spec G start p hs).1
    | succ i => exact zero_le.trans_lt (nextGoodTime_spec G _ p hs).1
  exact WithTop.coe_lt_coe.mp hpos

theorem couplingAttemptTime_dist_since_start_le {Ξ V : Type*} [PseudoMetricSpace V]
    (G : ℕ → Set Ξ) (F : ℕ → ℕ → Set Ξ) (start : Ξ → WithTop ℕ) (p : Ξ)
    (e : ℕ → V) (hconst : ∀ s t, s ≤ t → p ∉ F s t → e t = e s)
    {K : ℝ} (hK : 0 ≤ K) {L T : ℕ} (hwin : HasGoodWindows G L T p)
    (hstep : ∀ k < T, dist (e k) (e (k + 1)) ≤ K)
    (i : ℕ) {s t : ℕ} (hs : couplingAttemptTime G F start i p = s)
    (hst : s ≤ t) (htT : t ≤ T)
    (hnext : (t : WithTop ℕ) < couplingAttemptTime G F start (i + 1) p) :
    dist (e t) (e s) ≤ (L : ℝ) * K := by
  by_cases hbefore : (t : WithTop ℕ) < firstDisagreementTime F (couplingAttemptTime G F start i) p
  · rw [couplingAttemptTime_constant_before G F start p e hconst i hs hst hbefore, dist_self]
    exact mul_nonneg (Nat.cast_nonneg _) hK
  · have hfail : firstDisagreementTime F (couplingAttemptTime G F start i) p ≤ t := le_of_not_gt hbefore
    have hfinite := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) hfail
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfinite
    obtain ⟨s', hs', hsu, _⟩ := firstDisagreementTime_spec F _ p hu.symm
    have heq : s' = s := WithTop.coe_injective (hs'.symm.trans hs)
    subst s'
    have hut : u ≤ t := by
      rw [← hu] at hfail
      exact WithTop.coe_le_coe.mp hfail
    have hgap := couplingAttemptTime_next_gap G F start p i hu.symm (hut.trans htT) hwin
    have htgap : t < u + L := WithTop.coe_lt_coe.mp (hnext.trans_le hgap)
    have he : e (u - 1) = e s := by
      apply couplingAttemptTime_constant_before G F start p e hconst i hs (by omega)
      rw [← hu]
      exact WithTop.coe_lt_coe.mpr (show u - 1 < u from by omega)
    rw [← he]
    calc
      _ ≤ ((t - (u - 1) : ℕ) : ℝ) * K := dist_le_steps_mul e hstep (by omega) htT
      _ ≤ (L : ℝ) * K := by
        gcongr
        omega

/-- If attempt N has not started by t, at most N completed attempts can
contribute waiting gaps before t. The extra interval is the initial wait. -/
theorem couplingAttemptTime_discrepancy_le {Ξ V : Type*} [PseudoMetricSpace V]
    (G : ℕ → Set Ξ) (F : ℕ → ℕ → Set Ξ) (start : Ξ → WithTop ℕ) (p : Ξ)
    (e : ℕ → V) (hconst : ∀ s t, s ≤ t → p ∉ F s t → e t = e s)
    (hstart : start p = 0) {K : ℝ} (hK : 0 ≤ K) {L T : ℕ}
    (hwin : HasGoodWindows G L T p)
    (hstep : ∀ k < T, dist (e k) (e (k + 1)) ≤ K) (N : ℕ) :
    ∀ t ≤ T, (t : WithTop ℕ) < couplingAttemptTime G F start N p →
      dist (e t) (e 0) ≤ ((N + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * K := by
  induction N with
  | zero =>
      intro t htT ht
      have hgap : couplingAttemptTime G F start 0 p ≤ (L : WithTop ℕ) := by
        simpa using couplingAttemptTime_initial_gap G F start p (s := 0) hstart (Nat.zero_le T) hwin
      have htL : t < L := by
        have h := ht.trans_le hgap
        exact WithTop.coe_lt_coe.mp h
      calc
        _ ≤ (t : ℝ) * K := by simpa using dist_le_steps_mul e hstep (Nat.zero_le t) htT
        _ ≤ _ := by
          simp only [Nat.zero_add, Nat.cast_one, one_mul]
          gcongr
          omega
  | succ N ih =>
      intro t htT ht
      by_cases hprev : (t : WithTop ℕ) < couplingAttemptTime G F start N p
      · exact (ih t htT hprev).trans (by gcongr; omega)
      · have hprev' : couplingAttemptTime G F start N p ≤ t := le_of_not_gt hprev
        have hfinite := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) hprev'
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfinite
        have hst : s ≤ t := by
          rw [← hs] at hprev'
          exact WithTop.coe_le_coe.mp hprev'
        have hspos := couplingAttemptTime_pos G F start p N hs.symm
        have hprevbound := ih (s - 1) (by omega) (by
          rw [← hs]
          exact WithTop.coe_lt_coe.mpr (show s - 1 < s from by omega))
        have hstepbound : dist (e s) (e (s - 1)) ≤ K := by
          have h := hstep (s - 1) (by omega)
          have hs' : s - 1 + 1 = s := by omega
          simpa only [hs', dist_comm] using h
        have hwait := couplingAttemptTime_dist_since_start_le G F start p e hconst hK hwin
          hstep N hs.symm hst htT ht
        calc
          _ ≤ dist (e t) (e s) + (dist (e s) (e (s - 1)) + dist (e (s - 1)) (e 0)) :=
            (dist_triangle (e t) (e s) (e 0)).trans
              (add_le_add le_rfl (dist_triangle (e s) (e (s - 1)) (e 0)))
          _ ≤ (L : ℝ) * K + (K + ((N + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) * K) :=
            add_le_add hwait (add_le_add hstepbound hprevbound)
          _ = _ := by push_cast; ring

end Capacity
