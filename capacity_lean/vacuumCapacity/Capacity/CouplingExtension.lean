import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.HasLaw

/-! Glue a coupling to a new realization of its second marginal.

This is the common-probability-space step needed when concatenation and
KMT initially provide different couplings. Conditional distributions are
constructed by Mathlib; compatibility of the two couplings is proved.
The first marginal must be standard Borel. No such restriction is imposed
on the probability space carrying the new realization.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Capacity

theorem map_compProd_comap {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (ν : Measure C) [SFinite ν] (κ : Kernel B A) [IsSFiniteKernel κ]
    {f : C → B} (hf : Measurable f) :
    (ν ⊗ₘ κ.comap f hf).map (fun q : C × A => (f q.1, q.2)) =
      ν.map f ⊗ₘ κ := by
  ext E hE
  have hm : Measurable (fun q : C × A => (f q.1, q.2)) := by fun_prop
  rw [Measure.map_apply hm hE,
    Measure.compProd_apply (hE.preimage hm),
    Measure.compProd_apply hE,
    lintegral_map (κ.measurable_kernel_prodMk_left hE) hf]
  rfl

variable {A B C : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B] [MeasurableSpace C]

/-- Add an A-valued variable conditionally on f, preserving the old A-B
joint distribution and the entire new C-valued variable. -/
def couplingExtension (γ : Measure (A × B)) [IsFiniteMeasure γ]
    (ν : Measure C) (f : C → B) (hf : Measurable f) : Measure (C × A) :=
  ν ⊗ₘ (condDistrib Prod.fst Prod.snd γ).comap f hf

instance couplingExtension_probability (γ : Measure (A × B)) [IsFiniteMeasure γ]
    (ν : Measure C) [IsProbabilityMeasure ν] (f : C → B) (hf : Measurable f) :
    IsProbabilityMeasure (couplingExtension γ ν f hf) := by
  unfold couplingExtension
  infer_instance

theorem couplingExtension_fst (γ : Measure (A × B)) [IsFiniteMeasure γ]
    (ν : Measure C) [SFinite ν] (f : C → B) (hf : Measurable f) :
    HasLaw Prod.fst ν (couplingExtension γ ν f hf) := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  exact Measure.fst_compProd _ _

theorem couplingExtension_joint (γ : Measure (A × B)) [IsFiniteMeasure γ]
    (ν : Measure C) [SFinite ν] (f : C → B) (hf : Measurable f)
    (hcommon : ν.map f = γ.map Prod.snd) :
    HasLaw (fun q : C × A => (q.2, f q.1)) γ (couplingExtension γ ν f hf) := by
  refine ⟨(measurable_snd.prodMk (hf.comp measurable_fst)).aemeasurable, ?_⟩
  have h := map_compProd_comap ν (condDistrib Prod.fst Prod.snd γ) hf
  rw [hcommon, compProd_map_condDistrib measurable_fst.aemeasurable] at h
  have hm : Measurable (fun q : C × A => (f q.1, q.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  calc
    _ = ((couplingExtension γ ν f hf).map (fun q : C × A => (f q.1, q.2))).map Prod.swap := by
      rw [Measure.map_map measurable_swap hm]
      rfl
    _ = (γ.map Prod.swap).map Prod.swap := by unfold couplingExtension; rw [h]; rfl
    _ = γ := by rw [Measure.map_map measurable_swap measurable_swap]; simp

end Capacity
