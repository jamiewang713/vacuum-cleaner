import Capacity.NoiseTailLaw

/-! Deterministic restart and past measurability for a noise-driven recursion.
Conditioning on a known past event leaves the entire unused search stream
independent of the saved state. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

def noisePrefixFill {Ω : Type*} (default : Ω) (n : ℕ)
    (z : Finset.range n → Ω) (k : ℕ) : Ω :=
  if hk : k < n then z ⟨k, Finset.mem_range.mpr hk⟩ else default

theorem measurable_noisePrefixFill {Ω : Type*} [MeasurableSpace Ω] (default : Ω) (n : ℕ) :
    Measurable (noisePrefixFill default n) := by
  apply measurable_pi_lambda
  intro k
  by_cases hk : k < n
  · simpa only [noisePrefixFill, dif_pos hk] using
      (measurable_pi_apply (⟨k, Finset.mem_range.mpr hk⟩ : Finset.range n) :
        Measurable (fun z : Finset.range n → Ω => z ⟨k, Finset.mem_range.mpr hk⟩))
  · simpa only [noisePrefixFill, dif_neg hk] using
      (measurable_const : Measurable (fun _ : Finset.range n → Ω => default))

def noiseRunPast {A Ω : Type*} (f : ℕ → A × Ω → A) (default : Ω) (n : ℕ)
    (p : A × (Finset.range n → Ω)) : A :=
  noiseRun f p.1 (noisePrefixFill default n p.2) n

theorem measurable_noiseRunPast {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (default : Ω) (n : ℕ) :
    Measurable (noiseRunPast f default n) :=
  (measurable_noiseRun_joint f hf n).comp
    (measurable_fst.prodMk ((measurable_noisePrefixFill default n).comp measurable_snd))

theorem noiseRunPast_noisePast {A Ω : Type*} (f : ℕ → A × Ω → A)
    (default : Ω) (n : ℕ) (p : A × (ℕ → Ω)) :
    noiseRunPast f default n (noisePast n p) = noiseRun f p.1 p.2 n := by
  apply noiseRun_congr
  intro k hk
  simp only [noisePast, noisePrefix, noisePrefixFill, dif_pos hk]

theorem noiseRun_add {A Ω : Type*} (f : ℕ → A × Ω → A)
    (a : A) (ω : ℕ → Ω) (n k : ℕ) :
    noiseRun f a ω (n + k) =
      noiseRun (fun j => f (n + j)) (noiseRun f a ω n) (noiseTail n ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change f (n + k) (noiseRun f a ω (n + k), ω (n + k)) =
        f (n + k) (noiseRun (fun j => f (n + j)) (noiseRun f a ω n) (noiseTail n ω) k, ω (n + k))
      rw [ih]

theorem noiseRun_restrict_tail_law
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (σ : Measure A) [IsFiniteMeasure σ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (n : ℕ)
    {B : Set (A × (ℕ → Ω))}
    (hB : MeasurableSet[MeasurableSpace.comap (noisePast n) inferInstance] B) :
    ((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).restrict B).map
      (fun p => (noiseRun f p.1 p.2 n, noiseTail n p.2)) =
      (((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).restrict B).map
        (fun p => noiseRun f p.1 p.2 n)).prod (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have h := noisePast_restrict_tail_law σ μ n hB
    (measurable_noiseRunPast f hf (Classical.ofNonempty : Ω) n)
  simpa only [noiseRunPast_noisePast] using h

theorem noiseRun_past_event_bound
    {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (σ : Measure A) [IsFiniteMeasure σ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (n : ℕ)
    {B : Set (A × (ℕ → Ω))}
    (hB : MeasurableSet[MeasurableSpace.comap (noisePast n) inferInstance] B)
    {F : Set (A × (ℕ → Ω))} (hF : MeasurableSet F)
    {q : A → ℝ≥0∞} (hq : Measurable q)
    (hbound : ∀ a, (Measure.infinitePi (fun _ : ℕ => μ)) {ω | (a, ω) ∈ F} ≤ q a) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
        {p | p ∈ B ∧ (noiseRun f p.1 p.2 n, noiseTail n p.2) ∈ F} ≤
      ∫⁻ p in B, q (noiseRun f p.1 p.2 n) ∂(σ.prod (Measure.infinitePi (fun _ : ℕ => μ))) := by
  let M := σ.prod (Measure.infinitePi (fun _ : ℕ => μ))
  let R := fun p : A × (ℕ → Ω) => noiseRun f p.1 p.2 n
  have hR : Measurable R := measurable_noiseRun_joint f hf n
  have hp : Measurable (fun p : A × (ℕ → Ω) => (R p, noiseTail n p.2)) :=
    hR.prodMk ((measurable_noiseTail n).comp measurable_snd)
  have heq : M {p | p ∈ B ∧ (R p, noiseTail n p.2) ∈ F} =
      ((M.restrict B).map (fun p => (R p, noiseTail n p.2))) F := by
    rw [Measure.map_apply hp hF, Measure.restrict_apply (hF.preimage hp)]
    congr 1
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_comm]
  change M {p | p ∈ B ∧ (R p, noiseTail n p.2) ∈ F} ≤ _
  rw [heq, noiseRun_restrict_tail_law σ μ f hf n hB, Measure.prod_apply hF]
  calc
    _ ≤ ∫⁻ a, q a ∂(M.restrict B).map R := lintegral_mono hbound
    _ = _ := lintegral_map hq hR

end Capacity
