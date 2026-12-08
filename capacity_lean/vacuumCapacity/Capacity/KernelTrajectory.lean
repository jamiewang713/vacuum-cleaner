import Capacity.DemonSequentialCoupling
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Realize the sequential couplings on one probability space. The trajectory
kernel gives the next transition conditional on the entire joint trajectory,
and its time marginals are the finite evolution measures. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory Preorder
open scoped Classical ENNReal

namespace Capacity

def evolutionHistoryKernel {A : Type*} [MeasurableSpace A]
    (κ : ℕ → Kernel A A) (n : ℕ) : Kernel ((i : Finset.Iic n) → A) A :=
  (κ n).comap (fun r => r ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance evolutionHistoryKernel_isMarkov {A : Type*} [MeasurableSpace A]
    (κ : ℕ → Kernel A A) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsMarkovKernel (evolutionHistoryKernel κ n) := by
  unfold evolutionHistoryKernel
  infer_instance

def kernelTrajectory {A : Type*} [MeasurableSpace A]
    (σ : Measure A) (κ : ℕ → Kernel A A) [∀ n, IsMarkovKernel (κ n)] : Measure (ℕ → A) :=
  Kernel.trajMeasure σ (evolutionHistoryKernel κ)

instance kernelTrajectory_probability {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (κ : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κ n)] : IsProbabilityMeasure (kernelTrajectory σ κ) := by
  unfold kernelTrajectory
  infer_instance

theorem kernelTrajectory_full_past_next {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (κ : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    ((kernelTrajectory σ κ).map (frestrictLe n)) ⊗ₘ evolutionHistoryKernel κ n =
      (kernelTrajectory σ κ).map (fun r => (frestrictLe n r, r (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

theorem kernelTrajectory_zero {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (κ : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κ n)] :
    (kernelTrajectory σ κ).map (fun r => r 0) = σ := by
  have hz : (kernelTrajectory σ κ).map (frestrictLe 0) =
      σ.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => A)).symm := by
    rw [kernelTrajectory, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have he : Measurable (fun r : (i : Finset.Iic 0) → A => r ⟨0, by simp⟩) :=
    measurable_pi_apply _
  calc
    _ = ((kernelTrajectory σ κ).map (frestrictLe 0)).map
        (fun r : (i : Finset.Iic 0) → A => r ⟨0, by simp⟩) :=
      (Measure.map_map he (measurable_frestrictLe 0)).symm
    _ = _ := by
      rw [hz, Measure.map_map he (MeasurableEquiv.measurable _)]
      have hid : (fun r : (i : Finset.Iic 0) → A => r ⟨0, by simp⟩) ∘
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => A)).symm = id := by
        funext a
        simp [MeasurableEquiv.piUnique]
      rw [hid, Measure.map_id]

theorem kernelTrajectory_current_next {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (κ : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (kernelTrajectory σ κ).map (fun r => (r n, r (n + 1))) =
      ((kernelTrajectory σ κ).map (fun r => r n)) ⊗ₘ κ n := by
  let last := fun r : (i : Finset.Iic n) → A => r ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hlast : Measurable last := measurable_pi_apply _
  have hproj := kernel_projection_compProd
    ((kernelTrajectory σ κ).map (frestrictLe n)) (evolutionHistoryKernel κ n) (κ n)
      hlast measurable_id (fun r => Measure.map_id)
  rw [kernelTrajectory_full_past_next] at hproj
  have hp : Measurable (fun p : ((i : Finset.Iic n) → A) × A => (last p.1, p.2)) :=
    (hlast.comp measurable_fst).prodMk measurable_snd
  have hpn : Measurable (fun r : ℕ → A => (frestrictLe n r, r (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  simp only [id_eq] at hproj
  rw [Measure.map_map hp hpn, Measure.map_map hlast (measurable_frestrictLe n)] at hproj
  exact hproj

theorem kernelTrajectory_marginal {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (κ : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (kernelTrajectory σ κ).map (fun r => r n) = kernelEvolution σ κ n := by
  induction n with
  | zero => exact kernelTrajectory_zero σ κ
  | succ n ih =>
      have h := congrArg (fun ρ : Measure (A × A) => ρ.map Prod.snd)
        (kernelTrajectory_current_next σ κ n)
      have hp : Measurable (fun r : ℕ → A => (r n, r (n + 1))) :=
        (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
      rw [Measure.map_map measurable_snd hp, ih] at h
      exact h

/-- Full-past tests include each measurable finite fibre of a joint stopping
time. Even on such a fibre, a projected next step has its own transition law. -/
theorem kernelTrajectory_projected_next_on_past_event
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (σ : Measure A) [IsProbabilityMeasure σ] (κ : ℕ → Kernel A A)
    [∀ n, IsMarkovKernel (κ n)] (η : ℕ → Kernel B B)
    {u : A → B} (hu : Measurable u)
    (h : ∀ n a, (κ n a).map u = η n (u a)) (n : ℕ)
    {P : Set ((i : Finset.Iic n) → A)} (hP : MeasurableSet P)
    {Q : Set B} (hQ : MeasurableSet Q) :
    kernelTrajectory σ κ {r | frestrictLe n r ∈ P ∧ u (r (n + 1)) ∈ Q} =
      ∫⁻ r in P, η n (u (r ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) Q
        ∂((kernelTrajectory σ κ).map (frestrictLe n)) := by
  let f := fun r : ℕ → A => (frestrictLe n r, r (n + 1))
  have hf : Measurable f :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  calc
    _ = ((kernelTrajectory σ κ).map f) (P ×ˢ (u ⁻¹' Q)) :=
      (Measure.map_apply hf (hP.prod (hQ.preimage hu))).symm
    _ = (((kernelTrajectory σ κ).map (frestrictLe n)) ⊗ₘ evolutionHistoryKernel κ n)
        (P ×ˢ (u ⁻¹' Q)) := by rw [kernelTrajectory_full_past_next]
    _ = _ := by
      rw [Measure.compProd_apply_prod hP (hQ.preimage hu)]
      apply setLIntegral_congr_fun hP
      intro r hr
      change κ n (r ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (u ⁻¹' Q) = _
      rw [← Measure.map_apply hu hQ, h]

end Capacity
