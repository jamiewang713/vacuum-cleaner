import Capacity.RadialHistoryKernel

/-! The revised H1 retains radial escape and adds the spatial transition input
used by capacity. Its constant is an explicit parameter, fixed across induction
horizons, and may grow with dimension up to exp(d^2). No estimate is asserted for the cleaner.
The inclusive horizon here implies the existing strict-horizon capacity input. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

def InclusiveSpatialH1 {d : ℕ} (law : Parameters.FreshLaw d) (T C : ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ T → ∀ u v : Space d,
    law u ((fun w => w t) ⁻¹' ball v (Real.sqrt d)) ≤
      ENNReal.ofReal C * min (ENNReal.ofReal (timeDecay d t))
        ((ENNReal.ofReal (dist v u)) ^ (-(d : ℝ) + 2 / (100 * (d : ℝ))))

theorem InclusiveSpatialH1.capacity {d : ℕ} {law : Parameters.FreshLaw d} {T C : ℝ}
    (h : InclusiveSpatialH1 law T C) : H1 law T C :=
  fun t ht hT => h t ht hT.le

theorem InclusiveSpatialH1.mono {d : ℕ} {law : Parameters.FreshLaw d} {S T C : ℝ}
    (h : InclusiveSpatialH1 law T C) (hST : S ≤ T) : InclusiveSpatialH1 law S C :=
  fun t ht hS => h t ht (hS.trans hST)

/-- The strengthened H1. The radial component is retained until a quantitative
spatial-to-radial implication, including small times and its constants, is proved. -/
structure CleanerH1 {d : ℕ} (law : Parameters.FreshLaw d) (T C : ℝ) : Prop where
  constant_pos : 0 < C
  constant_bound : C ≤ Real.exp ((d : ℝ) ^ 2)
  radial : RadialH1 law T
  spatial : InclusiveSpatialH1 law T C

theorem CleanerH1.capacity {d : ℕ} {law : Parameters.FreshLaw d} {T C : ℝ}
    (h : CleanerH1 law T C) : H1 law T C := h.spatial.capacity

theorem CleanerH1.mono {d : ℕ} {law : Parameters.FreshLaw d} {S T C : ℝ}
    (h : CleanerH1 law T C) (hST : S ≤ T) : CleanerH1 law S C :=
  ⟨h.constant_pos, h.constant_bound,
    fun t ht hS => h.radial t ht (hS.trans hST), h.spatial.mono hST⟩

end Capacity
