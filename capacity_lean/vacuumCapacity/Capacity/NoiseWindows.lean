import Capacity.NoiseRunRestart

/-! Disjoint consecutive windows of an independent stream have product law,
including empty windows. No strict increase of the deterministic cuts is needed. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace Capacity

def noiseWindowLength (cut : ℕ → ℕ) (i : ℕ) : ℕ := cut (i + 1) - cut i

def noiseWindows {Ω : Type*} (cut : ℕ → ℕ) (ω : ℕ → Ω)
    (i : ℕ) (j : Finset.range (noiseWindowLength cut i)) : Ω := ω (cut i + j)

theorem measurable_noiseWindows {Ω : Type*} [MeasurableSpace Ω] (cut : ℕ → ℕ) :
    Measurable (noiseWindows (Ω := Ω) cut) :=
  measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => measurable_pi_apply (cut i + j)))

theorem noiseWindows_index_injective {cut : ℕ → ℕ} (hcut : Monotone cut) :
    Function.Injective (fun p : (i : ℕ) × Finset.range (noiseWindowLength cut i) => cut p.1 + p.2.1) := by
  rintro ⟨i, r⟩ ⟨j, s⟩ h
  have hr := Finset.mem_range.mp r.2
  have hs := Finset.mem_range.mp s.2
  dsimp [noiseWindowLength] at hr hs
  dsimp at h
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have := hcut (show i + 1 ≤ j by omega)
      omega
    · exact hij
    · have := hcut (show j + 1 ≤ i by omega)
      omega
  subst j
  have hrs : r = s := Subtype.ext (by omega)
  subst s
  rfl

theorem noiseWindows_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {cut : ℕ → ℕ} (hcut : Monotone cut) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (noiseWindows cut) =
      Measure.infinitePi (fun i : ℕ =>
        Measure.infinitePi (fun _ : Finset.range (noiseWindowLength cut i) => μ)) := by
  let f := fun p : (i : ℕ) × Finset.range (noiseWindowLength cut i) => cut p.1 + p.2.1
  have hf : Function.Injective f := noiseWindows_index_injective hcut
  let e := MeasurableEquiv.piCurry (fun (i : ℕ) (_ : Finset.range (noiseWindowLength cut i)) => Ω)
  have heq : noiseWindows (Ω := Ω) cut = e ∘ (fun ω : ℕ → Ω => fun p => ω (f p)) := rfl
  rw [heq, ← Measure.map_map e.measurable (measurable_pi_lambda _ (fun p => measurable_pi_apply (f p))),
    Measure.map_infinitePi_infinitePi_of_inj hf]
  exact Measure.infinitePi_map_piCurry (fun (i : ℕ) (_ : Finset.range (noiseWindowLength cut i)) => μ)

theorem noisePrefix_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (noisePrefix n) =
      Measure.infinitePi (fun _ : Finset.range n => μ) :=
  Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective

end Capacity
