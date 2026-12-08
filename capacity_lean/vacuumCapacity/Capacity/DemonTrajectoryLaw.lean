import Capacity.DemonAdaptiveTrajectory

/-! Full endpoint-path laws for sequential couplings. A transition marginal
preserves earlier recorded coordinates almost surely. Thus every finite
endpoint path can be recovered from one later record, and projective-limit
uniqueness upgrades the record marginal laws to a full path law. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem observedRecord_endpoint_le {d : ℕ} {D : Set (Space d)} {E : Type*}
    [MeasurableSpace E] (π : Policy d D E) (e : E) (start : Space d)
    (q : Configuration d) {j k : ℕ} (hjk : j ≤ k) :
    (observedRecord π e start k q).2 j = path q.1 π e start j := by
  have h := congrArg (fun r : Record d => r.2 j) (observed_record_le q.1 π e start hjk)
  simpa only [observedRecord, observed, min_eq_left hjk, min_self, path] using h

theorem coherent_records_endpoint {d : ℕ} (n : ℕ) (r : ℕ → Record d)
    (h : ∀ k, observed (n + k) (r (k + 1)) = observed (n + k) (r k))
    {j k : ℕ} (hjk : j ≤ k) : (r j).2 (n + j) = (r k).2 (n + j) := by
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst j
      rfl
  | succ k ih =>
      by_cases heq : j = k + 1
      · subst j; rfl
      · have hk : j ≤ k := by omega
        have he := congrArg (fun s : Record d => s.2 (n + j)) (h k)
        simp only [observed, min_eq_left (Nat.add_le_add_left hk n)] at he
        exact (ih hk).trans he.symm

def trajectoryPath {d : ℕ} {A E : Type*} (n : ℕ) (u : A → E × Record d)
    (r : ℕ → A) : Path d := fun k => (u (r k)).2.2 (n + k)

theorem measurable_trajectoryPath {d : ℕ} {A E : Type*}
    [MeasurableSpace A] [MeasurableSpace E] (n : ℕ)
    {u : A → E × Record d} (hu : Measurable u) : Measurable (trajectoryPath n u) :=
  measurable_pi_lambda _ (fun k => ((measurable_pi_apply (n + k)).comp
    (measurable_snd.comp measurable_snd)).comp (hu.comp (measurable_pi_apply k)))

end Demon

section Trajectory
variable {d : ℕ} {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ)
    (σ : Measure A) [IsProbabilityMeasure σ]
    (Γ : ℕ → Kernel A A) [∀ k, IsMarkovKernel (Γ k)]
    {u : A → E × Demon.Record d} (hu : Measurable u)
    (hσ : σ.map u = (ν.prod μ).map (Demon.observation config π start n))
    (hΓ : ∀ k a, (Γ k a).map u = Demon.stepKernel μ hc π hD (n + k) (u a))

include hProcess hc hd hu hσ hΓ

theorem UnitPoissonCountLaw.demon_projected_trajectory_record_law (k : ℕ) :
    (kernelTrajectory σ Γ).map (fun r => u (r k)) =
      (ν.prod μ).map (Demon.observation config π start (n + k)) := by
  calc
    _ = ((kernelTrajectory σ Γ).map (fun r => r k)).map u :=
      (Measure.map_map hu (measurable_pi_apply k)).symm
    _ = _ := by
      rw [kernelTrajectory_marginal,
        kernelEvolution_projection σ Γ (fun j => Demon.stepKernel μ hc π hD (n + j)) hu hΓ,
        hσ]
      exact hProcess.demon_step_evolution_law hc hd ν π hD start n k

theorem UnitPoissonCountLaw.demon_projected_trajectory_next_law (k : ℕ) :
    (kernelTrajectory σ Γ).map (fun r => (u (r k), u (r (k + 1)))) =
      (ν.prod μ).map (fun p => (Demon.observation config π start (n + k) p,
        Demon.observation config π start (n + k + 1) p)) := by
  have hp : Measurable (fun p : A × A => (u p.1, u p.2)) :=
    (hu.comp measurable_fst).prodMk (hu.comp measurable_snd)
  have hr : Measurable (fun r : ℕ → A => (r k, r (k + 1))) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  calc
    _ = ((kernelTrajectory σ Γ).map (fun r => (r k, r (k + 1)))).map
        (fun p : A × A => (u p.1, u p.2)) := (Measure.map_map hp hr).symm
    _ = _ := by
      rw [kernelTrajectory_current_next, kernel_projection_compProd _ _ _ hu hu (hΓ k),
        Measure.map_map hu (measurable_pi_apply k)]
      simp only [Function.comp_def]
      rw [hProcess.demon_projected_trajectory_record_law hc hd ν π hD start n σ Γ hu hσ hΓ k]
      exact (hProcess.demon_step_kernel_law hc hd ν π hD start (n + k)).symm

theorem UnitPoissonCountLaw.demon_trajectory_records_coherent_ae :
    ∀ᵐ r ∂kernelTrajectory σ Γ, ∀ k,
      Demon.observed (n + k) (u (r (k + 1))).2 = Demon.observed (n + k) (u (r k)).2 := by
  rw [ae_all_iff]
  intro k
  let P := fun p : (E × Demon.Record d) × (E × Demon.Record d) =>
    Demon.observed (n + k) p.2.2 = Demon.observed (n + k) p.1.2
  have hP : MeasurableSet {p | P p} := measurableSet_eq_fun
    ((Demon.measurable_observed (n + k)).comp (measurable_snd.comp measurable_snd))
    ((Demon.measurable_observed (n + k)).comp (measurable_snd.comp measurable_fst))
  have hr : Measurable (fun r : ℕ → A => (u (r k), u (r (k + 1)))) :=
    (hu.comp (measurable_pi_apply k)).prodMk (hu.comp (measurable_pi_apply (k + 1)))
  have ha : Measurable (fun p : E × Ω =>
      (Demon.observation config π start (n + k) p,
        Demon.observation config π start (n + k + 1) p)) :=
    (Demon.measurable_observation hc π hD start (n + k)).prodMk
      (Demon.measurable_observation hc π hD start (n + k + 1))
  apply (ae_map_iff hr.aemeasurable hP).mp
  rw [hProcess.demon_projected_trajectory_next_law hc hd ν π hD start n σ Γ hu hσ hΓ k]
  apply (ae_map_iff ha.aemeasurable hP).mpr
  apply Filter.Eventually.of_forall
  intro p
  change Demon.observed (n + k)
      (Demon.observed (n + k + 1) (Demon.record (config p.2).1 π p.1 start (n + k + 1))) =
    Demon.observed (n + k) (Demon.observed (n + k) (Demon.record (config p.2).1 π p.1 start (n + k)))
  rw [Demon.observed_nested (Nat.le_succ _), Demon.observed_idempotent]
  exact Demon.observed_record_le _ π _ _ (Nat.le_succ _)

theorem UnitPoissonCountLaw.demon_trajectory_path_law :
    (kernelTrajectory σ Γ).map (Demon.trajectoryPath n u) =
      (ν.prod μ).map (fun p : E × Ω => fun k => Demon.path (config p.2).1 π p.1 start (n + k)) := by
  let M := kernelTrajectory σ Γ
  let V := Demon.trajectoryPath n u
  let W := fun p : E × Ω => fun k => Demon.path (config p.2).1 π p.1 start (n + k)
  have hV : Measurable V := Demon.measurable_trajectoryPath n hu
  have hwhole : Measurable (fun p : E × Ω => Demon.path (config p.2).1 π p.1 start) :=
    (Demon.measurable_path π hD start).comp ((hc.comp measurable_snd).prodMk measurable_fst)
  have hshift : Measurable (fun v : Path d => fun k => v (n + k)) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (n + k))
  have hW : Measurable W := by
    have h := hshift.comp hwhole
    exact h
  let P := fun I : Finset ℕ => ((ν.prod μ).map W).map I.restrict
  have hP : ∀ I, IsFiniteMeasure (P I) := fun I => by dsimp [P]; infer_instance
  have hlimit : IsProjectiveLimit ((ν.prod μ).map W) P := fun _ => rfl
  apply IsProjectiveLimit.unique (P := P) _ hlimit
  intro I
  let K := I.sup id
  let f := fun o : E × Demon.Record d => fun i : I => o.2.2 (n + i.1)
  have hf : Measurable f := measurable_pi_lambda _ (fun i =>
    ((measurable_pi_apply (n + i.1)).comp (measurable_snd.comp measurable_snd)))
  have hk (i : I) : i.1 ≤ K := Finset.le_sup (f := id) i.2
  have hr : Measurable (fun r : ℕ → A => u (r K)) := hu.comp (measurable_pi_apply K)
  have heq : (fun r : ℕ → A => I.restrict (V r)) =ᵐ[M] fun r => f (u (r K)) := by
    filter_upwards [hProcess.demon_trajectory_records_coherent_ae hc hd ν π hD start n
      σ Γ hu hσ hΓ] with r hr
    funext i
    exact Demon.coherent_records_endpoint n (fun k => (u (r k)).2) (hr) (hk i)
  calc
    _ = M.map (fun r => I.restrict (V r)) :=
      Measure.map_map (Finset.measurable_restrict I) hV
    _ = M.map (fun r => f (u (r K))) := Measure.map_congr heq
    _ = (M.map (fun r => u (r K))).map f := (Measure.map_map hf hr).symm
    _ = ((ν.prod μ).map (Demon.observation config π start (n + K))).map f := by
      rw [hProcess.demon_projected_trajectory_record_law hc hd ν π hD start n σ Γ hu hσ hΓ K]
    _ = (ν.prod μ).map (fun p => f (Demon.observation config π start (n + K) p)) :=
      Measure.map_map hf (Demon.measurable_observation hc π hD start (n + K))
    _ = P I := by
      change (ν.prod μ).map _ = ((ν.prod μ).map W).map I.restrict
      rw [Measure.map_map (Finset.measurable_restrict I) hW]
      apply Measure.map_congr
      apply Filter.Eventually.of_forall
      intro p
      funext i
      exact Demon.observedRecord_endpoint_le π p.1 start (config p.2) (Nat.add_le_add_left (hk i) n)

end Trajectory
end Capacity
