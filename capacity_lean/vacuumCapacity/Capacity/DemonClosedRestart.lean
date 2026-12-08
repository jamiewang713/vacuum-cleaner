import Capacity.DemonFillIn
import Capacity.DemonRestart

/-! Connect the closed-history Poisson fill-in to exact continuation. The
boundary compatibility premise is explicit until its almost-sure adaptive
version is proved. No boundary points are silently discarded. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def closedFilled (π : Policy d D E) (start : Space d) (n : ℕ)
    (p : (Configuration d × E) × Configuration d) : Configuration d :=
  spliceConfiguration (closure (swept p.1.1.1 π p.1.2 start n)) p.1.1 p.2

theorem measurable_closedFilled (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) : Measurable (closedFilled π start n) :=
  (measurable_recordSplice n).comp
    (((measurable_record π hD start n).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

def closedFreshPath (π : Policy d D E) (start : Space d) (n : ℕ)
    (p : (Configuration d × E) × Configuration d) : Path d :=
  greedyPath (closedFilled π start n p).1 (path p.1.1.1 π p.1.2 start n)

theorem measurable_closedFreshPath (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) : Measurable (closedFreshPath π start n) :=
  measurable_greedyPath (measurable_closedFilled π hD start n)
    (((measurable_pi_apply n).comp (measurable_path π hD start)).comp measurable_fst)

theorem closed_fill_continuation_eq {q : Configuration d} (hi : q.1.Infinite)
    (π : Policy d D E) (e : E) (start : Space d) (copy : Configuration d) (n H : ℕ)
    (hboundary : q.1 \ closure (swept q.1 π e start n) = q.1 \ swept q.1 π e start n)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      closedFreshPath π start n ((q, e), copy) k ∉ closure (swept q.1 π e start n))
    (hinside : ∀ k < H, closedFreshPath π start n ((q, e), copy) k ∈ D) :
    ∀ k ≤ H, path q.1 π e start (n + k) = closedFreshPath π start n ((q, e), copy) k := by
  let K := closure (swept q.1 π e start n)
  let f := closedFilled π start n ((q, e), copy)
  have ha : f.1 \ K = q.1 \ swept q.1 π e start n := by
    calc
      f.1 \ K = q.1 \ K := by
        ext z
        simp only [f, closedFilled, K, spliceConfiguration, mem_sdiff, mem_union,
          mem_inter_iff, mem_compl_iff]
        tauto
      _ = _ := hboundary
  have hr := infinite_sdiff_of_locallyFinite q.2 hi
    (history_bounded (record q.1 π e start n) n)
  have hfi : f.1.Infinite := (ha.symm ▸ hr).mono sdiff_subset
  have heq := greedyPath_erase_prefix_of_avoids f.2 hfi
    (path q.1 π e start n) H havoid
  rw [ha] at heq
  intro k hk
  exact (continuation_state_of_stays_inside q.2 hi π e start n k
    (fun j hj => by rw [heq j (by omega)]; exact hinside j (by omega))).1.trans (heq k hk)

end Demon
end Capacity
