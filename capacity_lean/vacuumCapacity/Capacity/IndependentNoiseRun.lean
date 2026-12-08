import Capacity.KernelTrajectory
import Mathlib.Probability.Independence.InfinitePi

/-! A measurable recursion driven by independent draws. Its finite state laws
are exactly the iteration of its randomized transition kernels. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace Capacity

def noiseRun {A Ω : Type*} (f : ℕ → A × Ω → A) (a : A) (ω : ℕ → Ω) : ℕ → A
  | 0 => a
  | n + 1 => f n (noiseRun f a ω n, ω n)

theorem measurable_noiseRun {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (a : A) (n : ℕ) :
    Measurable (fun ω => noiseRun f a ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hf n).comp (ih.prodMk (measurable_pi_apply n))

theorem measurable_noiseRun_joint {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (n : ℕ) :
    Measurable (fun p : A × (ℕ → Ω) => noiseRun f p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih => exact (hf n).comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

theorem noiseRun_congr {A Ω : Type*} (f : ℕ → A × Ω → A) (a : A)
    (n : ℕ) {ω ω' : ℕ → Ω} (h : ∀ k < n, ω k = ω' k) :
    noiseRun f a ω n = noiseRun f a ω' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [noiseRun, noiseRun, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem noiseRun_indep_next {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (a : A) (n : ℕ) :
    IndepFun (fun ω => noiseRun f a ω n) (fun ω => ω n) (Measure.infinitePi (fun _ : ℕ => μ)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let fill := fun z : (i : Finset.range n) → Ω => fun k : ℕ =>
    if hk : k < n then z ⟨k, Finset.mem_range.mpr hk⟩ else Classical.ofNonempty
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro k
    by_cases hk : k < n
    · simpa only [fill, dif_pos hk] using
        (measurable_pi_apply (⟨k, Finset.mem_range.mpr hk⟩ : Finset.range n) :
          Measurable (fun z : (i : Finset.range n) → Ω => z ⟨k, Finset.mem_range.mpr hk⟩))
    · simpa only [fill, dif_neg hk] using
        (measurable_const : Measurable (fun _ : (i : Finset.range n) → Ω => (Classical.ofNonempty : Ω)))
  let F := fun z : (i : Finset.range n) → Ω => noiseRun f a (fill z) n
  have hF : Measurable F := (measurable_noiseRun f hf a n).comp hfill
  have hdis : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
  have hind : iIndepFun (fun k (ω : ℕ → Ω) => ω k) (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (X := fun _ (ω : Ω) => ω) (fun _ => measurable_id)
  have h := (hind.indepFun_finset (Finset.range n) {n} hdis (fun k => measurable_pi_apply k)).comp
    hF (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
  have heq : (fun ω : ℕ → Ω => F (fun i : Finset.range n => ω i)) =
      fun ω => noiseRun f a ω n := by
    funext ω
    apply noiseRun_congr
    intro k hk
    simp only [fill, dif_pos hk]
  simpa only [Function.comp_def, heq] using h

theorem noiseRun_next_joint_law {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (a : A) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω => (noiseRun f a ω n, ω n)) =
      ((Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω => noiseRun f a ω n)).prod μ := by
  rw [(noiseRun_indep_next μ f hf a n).map_prod_eq_prod_map_map
    (measurable_noiseRun f hf a n).aemeasurable (measurable_pi_apply n).aemeasurable]
  rw [Measure.infinitePi_map_eval]

theorem noiseRun_marginal {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → A × Ω → A) (hf : ∀ n, Measurable (f n)) (a : A) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω => noiseRun f a ω n) =
      kernelEvolution (Measure.dirac a) (fun k => randomizedKernel μ (f k) (hf k)) n := by
  induction n with
  | zero => simp [noiseRun, kernelEvolution]
  | succ n ih =>
      have hpair : Measurable (fun p : A × Ω => (p.1, f n p)) := measurable_fst.prodMk (hf n)
      rw [kernelEvolution, randomizedKernel_prod_law, Measure.map_map measurable_snd hpair, ← ih]
      calc
        _ = ((Measure.infinitePi (fun _ : ℕ => μ)).map
            (fun ω => (noiseRun f a ω n, ω n))).map (f n) :=
          (Measure.map_map (hf n)
            ((measurable_noiseRun f hf a n).prodMk (measurable_pi_apply n))).symm
        _ = _ := by rw [noiseRun_next_joint_law μ f hf a n]; rfl

end Capacity
