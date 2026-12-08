import Capacity.RandomInitialNoiseRun
import Mathlib.Probability.Independence.Process.Basic

/-! The unused tail of an independent search stream is independent of the
initial random state and the entire revealed prefix. The same factorization
holds after restriction to any event measurable from that past. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

def noiseTail {Ω : Type*} (n : ℕ) (ω : ℕ → Ω) : ℕ → Ω := fun k => ω (n + k)

def noisePrefix {Ω : Type*} (n : ℕ) (ω : ℕ → Ω) : Finset.range n → Ω := fun k => ω k

def noisePast {A Ω : Type*} (n : ℕ) (p : A × (ℕ → Ω)) : A × (Finset.range n → Ω) :=
  (p.1, noisePrefix n p.2)

theorem measurable_noiseTail {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    Measurable (noiseTail (Ω := Ω) n) :=
  measurable_pi_lambda _ (fun k => measurable_pi_apply (n + k))

theorem measurable_noisePrefix {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) :
    Measurable (noisePrefix (Ω := Ω) n) :=
  measurable_pi_lambda _ (fun k => measurable_pi_apply k.1)

theorem measurable_noisePast {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] (n : ℕ) :
    Measurable (noisePast (A := A) (Ω := Ω) n) :=
  measurable_fst.prodMk ((measurable_noisePrefix n).comp measurable_snd)

theorem noiseTail_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (noiseTail n) =
      Measure.infinitePi (fun _ : ℕ => μ) := by
  have hind : iIndepFun (fun k (ω : ℕ → Ω) => ω k) (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (X := fun _ (ω : Ω) => ω) (fun _ => measurable_id)
  have ht := hind.precomp (g := fun k => n + k) (fun _ _ h => Nat.add_left_cancel h)
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω k => ω (n + k)) = _
  rw [ht.map_fun_eq_infinitePi_map (fun k => measurable_pi_apply (n + k))]
  simp only [Measure.infinitePi_map_eval]

theorem noisePrefix_indep_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IndepFun (noisePrefix n) (noiseTail n) (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have hind : iIndepFun (fun k (ω : ℕ → Ω) => ω k) (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (X := fun _ (ω : Ω) => ω) (fun _ => measurable_id)
  apply IndepFun.indepFun_process (measurable_noisePrefix n) (fun k => measurable_pi_apply (n + k))
  intro I
  let J := I.image (fun k => n + k)
  have hdis : Disjoint (Finset.range n) J := by
    apply Finset.disjoint_left.mpr
    intro k hk hJ
    obtain ⟨j, hj, hkj⟩ := Finset.mem_image.mp hJ
    have hkn := Finset.mem_range.mp hk
    omega
  let f := fun z : J → Ω => fun k : I => z ⟨n + k, Finset.mem_image.mpr ⟨k, k.2, rfl⟩⟩
  have hf : Measurable f := measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  exact (hind.indepFun_finset (Finset.range n) J hdis (fun k => measurable_pi_apply k)).comp
    measurable_id hf

theorem noisePrefix_tail_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω => (noisePrefix n ω, noiseTail n ω)) =
      ((Measure.infinitePi (fun _ : ℕ => μ)).map (noisePrefix n)).prod
        (Measure.infinitePi (fun _ : ℕ => μ)) := by
  rw [(noisePrefix_indep_tail μ n).map_prod_eq_prod_map_map
    (measurable_noisePrefix n).aemeasurable (measurable_noiseTail n).aemeasurable, noiseTail_law]

theorem noisePast_tail_joint_law {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (σ : Measure A) [IsFiniteMeasure σ] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p => (noisePast n p, noiseTail n p.2)) =
      ((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map (noisePast n)).prod
        (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have hpair : Measurable (fun p : A × (ℕ → Ω) => (noisePast n p, noiseTail n p.2)) :=
    (measurable_noisePast n).prodMk ((measurable_noiseTail n).comp measurable_snd)
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply hpair (hS.prod hT), Measure.prod_prod,
    Measure.map_apply (measurable_noisePast n) hS,
    Measure.prod_apply ((hS.prod hT).preimage hpair),
    Measure.prod_apply (hS.preimage (measurable_noisePast n)),
    ← lintegral_mul_const' _ _ (measure_ne_top _ T)]
  apply lintegral_congr
  intro a
  have hSa : MeasurableSet {z : Finset.range n → Ω | (a, z) ∈ S} :=
    hS.preimage measurable_prodMk_left
  have h := congrArg (fun ρ : Measure ((Finset.range n → Ω) × (ℕ → Ω)) =>
    ρ ({z | (a, z) ∈ S} ×ˢ T)) (noisePrefix_tail_joint_law μ n)
  rw [Measure.map_apply ((measurable_noisePrefix n).prodMk (measurable_noiseTail n)) (hSa.prod hT),
    Measure.prod_prod, Measure.map_apply (measurable_noisePrefix n) hSa] at h
  exact h

theorem noisePast_restrict_tail_law
    {A Ω O : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace O]
    (σ : Measure A) [IsFiniteMeasure σ] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    {B : Set (A × (ℕ → Ω))}
    (hB : MeasurableSet[MeasurableSpace.comap (noisePast n) inferInstance] B)
    {u : A × (Finset.range n → Ω) → O} (hu : Measurable u) :
    ((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).restrict B).map
      (fun p => (u (noisePast n p), noiseTail n p.2)) =
      (((σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).restrict B).map
        (fun p => u (noisePast n p))).prod (Measure.infinitePi (fun _ : ℕ => μ)) := by
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have ho : Measurable (fun p : A × (ℕ → Ω) => u (noisePast n p)) := hu.comp (measurable_noisePast n)
  have hp : Measurable (fun p : A × (ℕ → Ω) => (u (noisePast n p), noiseTail n p.2)) :=
    ho.prodMk ((measurable_noiseTail n).comp measurable_snd)
  have hp₀ : Measurable (fun p : A × (ℕ → Ω) => (noisePast n p, noiseTail n p.2)) :=
    (measurable_noisePast n).prodMk ((measurable_noiseTail n).comp measurable_snd)
  apply Measure.ext_prod
  intro S T hS hT
  have h := congrArg (fun ρ : Measure ((A × (Finset.range n → Ω)) × (ℕ → Ω)) =>
    ρ ((C ∩ u ⁻¹' S) ×ˢ T)) (noisePast_tail_joint_law σ μ n)
  rw [Measure.map_apply hp₀ ((hC.inter (hS.preimage hu)).prod hT),
    Measure.prod_prod, Measure.map_apply (measurable_noisePast n) (hC.inter (hS.preimage hu))] at h
  rw [Measure.map_apply hp (hS.prod hT), Measure.restrict_apply ((hS.prod hT).preimage hp),
    Measure.prod_prod, Measure.map_apply ho hS, Measure.restrict_apply (hS.preimage ho)]
  simpa only [Set.preimage, Set.inter_def, mem_prod, mem_inter_iff, mem_ofPred_eq,
    and_assoc, and_comm, and_left_comm] using h

end Capacity
