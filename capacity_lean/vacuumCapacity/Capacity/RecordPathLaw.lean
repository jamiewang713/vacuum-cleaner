import Capacity.DemonTrajectoryLaw

/-! Reconstruct a full path law from coherent finite records on an arbitrary
sample space, including the explicit independent-search sample space. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical

namespace Capacity.Demon

theorem observedPath_law_of_marginals
    {d : ℕ} {Ξ Ξ' E : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ξ'] [MeasurableSpace E]
    (ρ : Measure Ξ) (τ : Measure Ξ') [IsFiniteMeasure τ] (n : ℕ)
    (r : Ξ → ℕ → E × Record d) (g : ℕ → Ξ' → E × Record d) (W : Ξ' → Path d)
    (hr : ∀ k, Measurable (fun ξ => r ξ k)) (hg : ∀ k, Measurable (g k)) (hW : Measurable W)
    (hmap : ∀ k, ρ.map (fun ξ => r ξ k) = τ.map (g k))
    (hcoh : ∀ᵐ ξ ∂ρ, ∀ k, observed (n + k) (r ξ (k + 1)).2 = observed (n + k) (r ξ k).2)
    (hprefix : ∀ ω j k, j ≤ k → (g k ω).2.2 (n + j) = W ω j) :
    ρ.map (fun ξ => fun k => (r ξ k).2.2 (n + k)) = τ.map W := by
  let V := fun ξ => fun k => (r ξ k).2.2 (n + k)
  have hV : Measurable V := measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply (n + k)).comp (measurable_snd.comp measurable_snd)).comp (hr k))
  let P := fun I : Finset ℕ => (τ.map W).map I.restrict
  have hP : ∀ I, IsFiniteMeasure (P I) := fun I => by dsimp [P]; infer_instance
  have hlimit : IsProjectiveLimit (τ.map W) P := fun _ => rfl
  apply IsProjectiveLimit.unique (P := P) _ hlimit
  intro I
  let K := I.sup id
  let f := fun o : E × Record d => fun i : I => o.2.2 (n + i.1)
  have hf : Measurable f := measurable_pi_lambda _ (fun i =>
    ((measurable_pi_apply (n + i.1)).comp (measurable_snd.comp measurable_snd)))
  have hk (i : I) : i.1 ≤ K := Finset.le_sup (f := id) i.2
  have heq : (fun ξ => I.restrict (V ξ)) =ᵐ[ρ] fun ξ => f (r ξ K) := by
    filter_upwards [hcoh] with ξ hξ
    funext i
    exact coherent_records_endpoint n (fun k => (r ξ k).2) hξ (hk i)
  calc
    _ = ρ.map (fun ξ => I.restrict (V ξ)) := Measure.map_map (Finset.measurable_restrict I) hV
    _ = ρ.map (fun ξ => f (r ξ K)) := Measure.map_congr heq
    _ = (ρ.map (fun ξ => r ξ K)).map f := (Measure.map_map hf (hr K)).symm
    _ = (τ.map (g K)).map f := by rw [hmap K]
    _ = τ.map (fun ω => f (g K ω)) := Measure.map_map hf (hg K)
    _ = P I := by
      change τ.map _ = (τ.map W).map I.restrict
      rw [Measure.map_map (Finset.measurable_restrict I) hW]
      apply Measure.map_congr
      apply Filter.Eventually.of_forall
      intro ω
      funext i
      exact hprefix ω i.1 K (hk i)

end Capacity.Demon
