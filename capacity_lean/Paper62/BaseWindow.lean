import Paper62.BaseWindowGeometry
import Paper62.BaseMonitorCrossing

/-! Window consequences of the strategy-uniform monitor bound in Proposition 4.1. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Classical ENNReal
namespace Capacity.Paper62

def relaxedBaseWindow {d : ℕ} (o : Space d) (R s₀ : ℝ) (tr : ℕ → ProtectedQuery d) (u L : ℕ) : Prop :=
  ∀ j < L, ∃ w ∈ ball o (2*R), (tr (u+j)).discovery = some w ∧ dist (tr (u+j)).center w ≤ 4*s₀ ∧
    ∀ s ∈ Icc s₀ R, protectedMass (ball o (4*R)) tr (u+j+1) (ball w s) ≤ ENNReal.ofReal (s^6)

namespace ProtectedPolicy
variable {d : ℕ} {E : Type*} [MeasurableSpace E] {o : Space d} {R s₀ sb C₀ : ℝ}

theorem completed_monitor_mass {D : Set (Space d)} (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (w : Space d) (s : ℝ) :
    protectedMass D (π.queryTrace e q) (n+1) (ball w s) =
      ENNReal.ofReal (π.partialMonitorMass e q n (π.queryTrace e q n).radius (ball w s)) := by
  let tr := π.queryTrace e q
  have hist : π.partialHistory e q n (tr n).radius = protectedHistory D tr (n+1) := calc
    _ = completedSweep D (π.history e q (n+1)) := (completedSweep_snoc D (π.history e q n) (tr n)).symm
    _ = completedSweep D (fun i : Fin (n+1) => tr i) := congrArg _ (funext (π.history_apply_trace e q (n+1)))
    _ = _ := completedSweep_eq_protectedHistory .. 
  rw [← π.partial_mass_ball e q n (tr n).radius w s,π.partial_history_mass_apply e q n (tr n).radius measurableSet_ball,hist]
  simp only [protectedMass,partialCount,eq_self,ite_true,tr]

/-- A short central query must discover the next center in the parent region.
Iterating this fact controls every intermediate center of the actual play. -/
theorem confined_query_window (hd : 25≤d) (π : ProtectedPolicy d (ball o (4*R)) E)
    (e : E) (q : Configuration d) (u L : ℕ) (start : (π.queryTrace e q u).center ∈ ball o R)
    (sp : 0<s₀) (top : s₀≤R/1000) (length : 4*s₀*L≤R/d)
    (radius : ∀ j<L, dist (π.queryTrace e q (u+j)).center o≤R+R/d → ((π.queryTrace e q (u+j)).radius:ℝ)<4*s₀) :
    let tr := π.queryTrace e q
    (∀ j≤L, dist (tr (u+j)).center o≤R+4*s₀*j ∧ dist (tr (u+j)).center o≤R+R/d) ∧
    ∀ j<L, (tr (u+j)).discovery=some (tr (u+j+1)).center ∧ dist (tr (u+j)).center (tr (u+j+1)).center<4*s₀ := by
  intro tr
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have rp : 0<R := by linarith only [sp,top]
  have rd := div_le_div_of_nonneg_left rp.le (by norm_num : (0:ℝ)<25) dr
  have step (j : ℕ) (hj : j < L) (ct : dist (tr (u+j)).center o ≤ R+R/d) :
      (tr (u+j)).discovery = some (tr (u+j+1)).center ∧ dist (tr (u+j)).center (tr (u+j+1)).center < 4*s₀ := by
    let n := u+j
    have rad := radius j hj ct
    have feasible : (tr n).Feasible (ball o (4*R)) := π.observe_feasible n e (π.history e q n) q
    have next : (tr n).NextCenter (ball o (4*R)) (tr (n+1)).center := by
      change (π.queryTrace e q n).NextCenter _ (π.queryTrace e q (n+1)).center
      rw [π.queryTrace_center]
      simpa only [queryTrace,history,Fin.snoc_last] using π.next_center n (e,π.history e q (n+1))
    cases hw : (tr n).discovery with
    | none =>
      simp only [ProtectedQuery.Feasible,hw] at feasible
      obtain ⟨w,hw',distw⟩ := feasible (mem_ball.mpr (by linarith))
      have far := le_of_not_gt (show ¬ dist w o < 4*R from hw')
      have tri := dist_triangle w (tr n).center o
      rw [dist_comm w (tr n).center,distw] at tri
      change ((tr n).radius:ℝ) < 4*s₀ at rad
      exfalso; linarith
    | some w =>
      simp only [ProtectedQuery.Feasible,hw] at feasible
      simp only [ProtectedQuery.NextCenter,hw] at next
      change some w = some (tr (n+1)).center ∧ dist (tr n).center (tr (n+1)).center < 4*s₀
      rw [next]
      exact ⟨rfl,feasible.2.trans_lt rad⟩
  have bounds : ∀ j ≤ L, dist (tr (u+j)).center o ≤ R+4*s₀*j := by
    intro j
    induction j with
    | zero => intro _; simpa using (mem_ball.mp start).le
    | succ j ih =>
      intro hj
      have old := ih (by omega)
      have margin := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show j ≤ L by omega) : (j:ℝ) ≤ L) (show 0 ≤ 4*s₀ by linarith)
      have move := (step j (by omega) (by linarith)).2
      have tri := dist_triangle (tr (u+j+1)).center (tr (u+j)).center o
      rw [dist_comm (tr (u+j+1)).center (tr (u+j)).center] at tri
      change dist (tr (u+j+1)).center o ≤ R+4*s₀*(j+1:ℕ)
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [old,move,tri]
  have central j (hj : j ≤ L) : dist (tr (u+j)).center o ≤ R+R/d := by
    linarith [bounds j hj,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ L) (show 0 ≤ 4*s₀ by linarith)]
  exact ⟨fun j hj => ⟨bounds j hj,central j hj⟩,fun j hj => step j hj (central j hj.le)⟩

theorem relaxed_window_of_monitor_bounds (hd : 25 ≤ d) (π : ProtectedPolicy d (ball o (4*R)) E)
    (e : E) (q : Configuration d) (F : MonitorFamily d o (2.7*R) (s₀/50) sb (R/1000))
    (S : MonitorFamily d o (R+4*(R/d)) (s₀/50) s₀ (2*sb))
    (slo : (d:ℝ)^2 ≤ s₀) (order : s₀ ≤ sb) (top : sb ≤ R/1000) (hC : Real.log (108001*729) ≤ C₀)
    (u L : ℕ) (start : (π.queryTrace e q u).center ∈ ball o R) (length : 4*s₀*L ≤ R/d)
    (good : ∀ j < L, ∀ p ∈ F.tests (Real.exp (-C₀*d)) ∪ S.tests (1/10000),
      π.partialMonitorMass e q (u+j) (π.queryTrace e q (u+j)).radius (ball p.1 p.2.1) ≤ p.2.2) :
    relaxedBaseWindow o R s₀ (π.queryTrace e q) u L := by
  let tr := π.queryTrace e q
  have dr : (25:ℝ) ≤ d := by exact_mod_cast hd
  have s2 : 2 ≤ s₀ := by nlinarith [sq_nonneg ((d:ℝ)-1)]
  have rp : 0 < R := by linarith
  have rd := div_le_div_of_nonneg_left rp.le (by norm_num : (0:ℝ)<25) dr
  have geometry (j : ℕ) (hj : j < L) := π.base_window_relaxation hd e q (u+j) (tr (u+j)).radius F S s2 order top hC (good j hj)
  obtain ⟨positions,steps⟩ := π.confined_query_window hd e q u L start (by linarith) (order.trans top) length
    (fun j hj ct => π.base_window_query_radius hd e q (u+j) slo (order.trans top) ct (geometry j hj _ ct s₀ ⟨le_rfl,by linarith⟩))
  intro j hj
  have s := steps j hj
  have w := (positions (j+1) (by omega)).2
  change dist (tr (u+j+1)).center o ≤ R+R/d at w
  refine ⟨(tr (u+j+1)).center,mem_ball.mpr (by linarith),s.1,s.2.le,?_⟩
  intro t ht
  rw [π.completed_monitor_mass]
  exact ENNReal.ofReal_le_ofReal (geometry j hj _ w t ht)

end ProtectedPolicy
end Capacity.Paper62
