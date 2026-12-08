import Capacity.DemonSampledLaw
import Capacity.PrefixConcatenation

/-! Reattach a saved prefix to the independent-search continuation. Coherent
records recover every finite set of old and new endpoints jointly, so the
result has the full original path law, including past/future dependence. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity
namespace Demon

theorem coherent_records_coordinate {d : ℕ} (n : ℕ) (r : ℕ → Record d)
    (h : ∀ k, observed (n + k) (r (k + 1)) = observed (n + k) (r k))
    {a j k : ℕ} (ha : a ≤ n + j) (hjk : j ≤ k) : (r j).2 a = (r k).2 a := by
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst j
      rfl
  | succ k ih =>
      by_cases heq : j = k + 1
      · subst j; rfl
      · have hk : j ≤ k := by omega
        have hak : a ≤ n + k := by omega
        have he := congrArg (fun s : Record d => s.2 a) (h k)
        simp only [observed, min_eq_left hak] at he
        exact (ih hk).trans he.symm

def completedSamplePath {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E) (n : ℕ)
    (o : E × Record d) (ω : ℕ → Ω) : Path d :=
  fun k => (commonStepRun π n o (fun j => config (ω j)) (k - n)).2.2 k

theorem completedSamplePath_prefix {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E) (n : ℕ)
    (o : E × Record d) (ω : ℕ → Ω) {k : ℕ} (hk : k ≤ n) :
    completedSamplePath config π n o ω k = o.2.2 k := by
  simp only [completedSamplePath, Nat.sub_eq_zero_of_le hk, commonStepRun]

theorem completedSamplePath_suffix {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E) (n : ℕ)
    (o : E × Record d) (ω : ℕ → Ω) (k : ℕ) :
    completedSamplePath config π n o ω (n + k) = samplePath config π n o ω k := by
  simp only [completedSamplePath, Nat.add_sub_cancel_left, samplePath]

theorem measurable_completedSamplePath {d : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {config : Ω → Configuration d} (hc : Measurable config) {D : Set (Space d)}
    (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : (E × Record d) × (ℕ → Ω) => completedSamplePath config π n p.1 p.2) := by
  apply measurable_pi_lambda
  intro k
  have hr : Measurable (fun p : (E × Record d) × (ℕ → Ω) =>
      commonStepRun π n p.1 (fun j => config (p.2 j)) (k - n)) := by
    simp_rw [commonStepRun_eq_noiseRun]
    exact measurable_noiseRun_joint _ (measurable_searchSample hc π hD n) (k - n)
  exact ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).comp hr

theorem freezePath_completedSamplePath {d : ℕ} {Ω E : Type*} [MeasurableSpace E]
    (config : Ω → Configuration d) {D : Set (Space d)} (π : Policy d D E) (n : ℕ)
    (o : E × Record d) (ω : ℕ → Ω) :
    freezePath n (completedSamplePath config π n o ω) = freezePath n o.2.2 := by
  funext k
  exact completedSamplePath_prefix config π n o ω (min_le_right k n)

theorem observedFullPath_law_of_marginals
    {d : ℕ} {Ξ Ξ' E : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ξ'] [MeasurableSpace E]
    (ρ : Measure Ξ) (τ : Measure Ξ') [IsFiniteMeasure τ] (n : ℕ)
    (r : Ξ → ℕ → E × Record d) (g : ℕ → Ξ' → E × Record d) (W : Ξ' → Path d)
    (hr : ∀ k, Measurable (fun ξ => r ξ k)) (hg : ∀ k, Measurable (g k)) (hW : Measurable W)
    (hmap : ∀ k, ρ.map (fun ξ => r ξ k) = τ.map (g k))
    (hcoh : ∀ᵐ ξ ∂ρ, ∀ k, observed (n + k) (r ξ (k + 1)).2 = observed (n + k) (r ξ k).2)
    (hprefix : ∀ ω j k, j ≤ n + k → (g k ω).2.2 j = W ω j) :
    ρ.map (fun ξ => fun k => (r ξ (k - n)).2.2 k) = τ.map W := by
  let V := fun ξ => fun k => (r ξ (k - n)).2.2 k
  have hV : Measurable V := measurable_pi_lambda _ (fun k =>
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).comp (hr (k - n)))
  let P := fun I : Finset ℕ => (τ.map W).map I.restrict
  have hP : ∀ I, IsFiniteMeasure (P I) := fun I => by dsimp [P]; infer_instance
  have hlimit : IsProjectiveLimit (τ.map W) P := fun _ => rfl
  apply IsProjectiveLimit.unique (P := P) _ hlimit
  intro I
  let K := I.sup id
  let f := fun o : E × Record d => fun i : I => o.2.2 i.1
  have hf : Measurable f := measurable_pi_lambda _ (fun i =>
    (measurable_pi_apply i.1).comp (measurable_snd.comp measurable_snd))
  have hk (i : I) : i.1 ≤ K := Finset.le_sup (f := id) i.2
  have heq : (fun ξ => I.restrict (V ξ)) =ᵐ[ρ] fun ξ => f (r ξ K) := by
    filter_upwards [hcoh] with ξ hξ
    funext i
    apply coherent_records_coordinate n (fun k => (r ξ k).2) hξ
    · omega
    · have := hk i
      omega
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
      exact hprefix ω i.1 K ((hk i).trans (Nat.le_add_left K n))

end Demon

theorem UnitPoissonCountLaw.demon_completed_sample_path_law
    {d : ℕ} {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) (σ : Measure A) [IsProbabilityMeasure σ]
    {u : A → E × Demon.Record d} (hu : Measurable u)
    (hσ : σ.map u = (ν.prod μ).map (Demon.observation config π start n)) :
    (σ.prod (Measure.infinitePi (fun _ : ℕ => μ))).map
      (fun p : A × (ℕ → Ω) => Demon.completedSamplePath config π n (u p.1) p.2) =
      (ν.prod μ).map (fun p : E × Ω => Demon.path (config p.2).1 π p.1 start) := by
  apply Demon.observedFullPath_law_of_marginals (σ.prod (Measure.infinitePi (fun _ : ℕ => μ)))
    (ν.prod μ) n
    (fun (p : A × (ℕ → Ω)) k => Demon.commonStepRun π n (u p.1) (fun j => config (p.2 j)) k)
    (fun k => Demon.observation config π start (n + k))
    (fun p : E × Ω => Demon.path (config p.2).1 π p.1 start)
  · intro k
    simp_rw [Demon.commonStepRun_eq_noiseRun]
    exact (measurable_noiseRun_joint _ (Demon.measurable_searchSample hc π hD n) k).comp
      ((hu.comp measurable_fst).prodMk measurable_snd)
  · exact fun k => Demon.measurable_observation hc π hD start (n + k)
  · exact (Demon.measurable_path π hD start).comp ((hc.comp measurable_snd).prodMk measurable_fst)
  · exact hProcess.demon_sample_mixture_record_law hc hd ν π hD start n σ hu hσ
  · exact Filter.Eventually.of_forall (fun p k => Demon.commonStepRun_coherent π n _ _ k)
  · intro p j k hjk
    exact Demon.observedRecord_endpoint_le π p.1 start (config p.2) hjk

end Capacity
