import Capacity.NoiseRunRestart
import Mathlib.Probability.Process.Stopping

/-! The filtration of the initial state and completed independent searches. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace Capacity

def noiseFiltration {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] :
    Filtration ℕ (inferInstance : MeasurableSpace (A × (ℕ → Ω))) where
  seq n := MeasurableSpace.comap (noisePast n) inferInstance
  mono' := by
    intro n m hnm
    let g := fun p : A × (Finset.range m → Ω) =>
      (p.1, fun k : Finset.range n => p.2 ⟨k.1, Finset.mem_range.mpr
        ((Finset.mem_range.mp k.2).trans_le hnm)⟩)
    have hg : Measurable g := measurable_fst.prodMk
      (measurable_pi_lambda _ (fun k => (measurable_pi_apply _).comp measurable_snd))
    have heq : noisePast (A := A) (Ω := Ω) n = g ∘ noisePast m := rfl
    change MeasurableSpace.comap (noisePast (A := A) (Ω := Ω) n) _ ≤
      MeasurableSpace.comap (noisePast m) _
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  le' n := (measurable_noisePast n).comap_le

theorem noiseRun_measurable_past {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (default : Ω) (n : ℕ) :
    Measurable[(noiseFiltration (A := A) (Ω := Ω)) n]
      (fun p : A × (ℕ → Ω) => noiseRun f p.1 p.2 n) := by
  change Measurable[MeasurableSpace.comap (noisePast n) inferInstance]
    (fun p : A × (ℕ → Ω) => noiseRun f p.1 p.2 n)
  have h := (measurable_noiseRunPast f hf default n).comp (comap_measurable (noisePast n))
  simpa only [Function.comp_def, noiseRunPast_noisePast] using h

end Capacity
