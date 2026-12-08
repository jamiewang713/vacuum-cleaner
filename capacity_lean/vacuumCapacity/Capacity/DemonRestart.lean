import Capacity.DemonRandomization
import Capacity.PoissonFillIn

/-! A measurable fill-in construction and the exact deterministic criterion for
agreement until exit. This file does not yet identify the joint law of that
fill-in with an independent full Poisson configuration. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem measurable_moving_spliceConfiguration {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {q r : Ω → Configuration d} (hq : Measurable q) (hr : Measurable r)
    {A : Ω → Set (Space d)} (hA : MeasurableSet {p : Ω × Space d | p.2 ∈ A p.1}) :
    Measurable (fun ω => spliceConfiguration (A ω) (q ω) (r ω)) := by
  apply (measurable_configuration_iff _).mpr
  intro F
  simp only [configurationCount_splice]
  exact ((measurable_configurationCount F).comp
    (measurable_moving_restrictConfiguration hq
      (A := fun ω => (A ω)ᶜ) hA.compl)).add
    ((measurable_configurationCount F).comp
      (measurable_moving_restrictConfiguration hr hA))

namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def filled (π : Policy d D E) (start : Space d) (n : ℕ)
    (p : (Configuration d × E) × Configuration d) : Configuration d :=
  spliceConfiguration (swept p.1.1.1 π p.1.2 start n) p.1.1 p.2

theorem filled_agrees (π : Policy d D E) (start : Space d) (n : ℕ)
    (p : (Configuration d × E) × Configuration d) :
    (filled π start n p).1 \ swept p.1.1.1 π p.1.2 start n =
      p.1.1.1 \ swept p.1.1.1 π p.1.2 start n := by
  ext z
  simp only [filled, spliceConfiguration, mem_sdiff, mem_union, mem_inter_iff, mem_compl_iff]
  tauto

theorem measurable_filled (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) : Measurable (filled π start n) :=
  measurable_moving_spliceConfiguration (measurable_fst.comp measurable_fst) measurable_snd
    ((measurableSet_mem_swept π hD start n).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

def freshPath (π : Policy d D E) (start : Space d) (n : ℕ)
    (p : (Configuration d × E) × Configuration d) : Path d :=
  greedyPath (filled π start n p).1 (path p.1.1.1 π p.1.2 start n)

theorem measurable_freshPath (π : Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) : Measurable (freshPath π start n) :=
  measurable_greedyPath (measurable_filled π hD start n)
    (((measurable_pi_apply n).comp (measurable_path π hD start)).comp measurable_fst)

/-- Agreement forces avoidance of the old swept set; staying inside D makes
that avoidance sufficient as well. All histories and configurations are fixed. -/
theorem continuation_agreement_iff_avoids {S T : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (hT : LocallyFiniteConfiguration T)
    (π : Policy d D E) (e : E) (start : Space d) (n H : ℕ)
    (hagree : T \ swept S π e start n = S \ swept S π e start n)
    (hinside : ∀ k < H, greedyPath T (path S π e start n) k ∈ D) :
    (∀ k ≤ H, path S π e start (n + k) =
      greedyPath T (path S π e start n) k) ↔
    (∀ k : ℕ, 1 ≤ k → k ≤ H →
      greedyPath T (path S π e start n) k ∉ swept S π e start n) := by
  constructor
  · intro heq k hk hkH hmem
    rw [← heq k hkH] at hmem
    have htime : n + k = (n + k - 1) + 1 := by omega
    rw [htime] at hmem
    exact (path_succ_fresh hlocal hinfinite π e start (n + k - 1)).2
      (swept_mono S π e start (by omega) hmem)
  · intro havoid
    exact continuation_eq_of_fill_avoids hlocal hinfinite hT π e start n H
      hagree havoid hinside

theorem filled_continuation_eq {q : Configuration d} (hi : q.1.Infinite)
    (π : Policy d D E) (e : E) (start : Space d) (copy : Configuration d) (n H : ℕ)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      freshPath π start n ((q, e), copy) k ∉ swept q.1 π e start n)
    (hinside : ∀ k < H, freshPath π start n ((q, e), copy) k ∈ D) :
    ∀ k ≤ H, path q.1 π e start (n + k) = freshPath π start n ((q, e), copy) k :=
  continuation_eq_of_fill_avoids q.2 hi (filled π start n ((q, e), copy)).2
    π e start n H (filled_agrees π start n ((q, e), copy)) havoid hinside

/-- A deterministic error decomposition, valid for any law of the fill copy.
Identifying that law with a fresh independent cleaner is a separate obligation. -/
theorem filled_disagreement_probability_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (copy : Ω → Configuration d)
    {q : Configuration d} (hi : q.1.Infinite)
    (π : Policy d D E) (e : E) (start : Space d) (n H : ℕ) :
    μ {ω | ∃ k ≤ H,
      path q.1 π e start (n + k) ≠ freshPath π start n ((q, e), copy ω) k} ≤
    μ {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ H ∧
      freshPath π start n ((q, e), copy ω) k ∈ swept q.1 π e start n} +
    μ {ω | ∃ k < H, freshPath π start n ((q, e), copy ω) k ∉ D} := by
  apply (measure_mono (t := {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ H ∧
      freshPath π start n ((q, e), copy ω) k ∈ swept q.1 π e start n} ∪
    {ω | ∃ k < H, freshPath π start n ((q, e), copy ω) k ∉ D}) ?_).trans
      (measure_union_le _ _)
  intro ω hbad
  by_contra hnone
  have hnot := not_or.mp hnone
  have havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      freshPath π start n ((q, e), copy ω) k ∉ swept q.1 π e start n :=
    fun k hk hkH h => hnot.1 ⟨k, hk, hkH, h⟩
  have hinside : ∀ k < H, freshPath π start n ((q, e), copy ω) k ∈ D := by
    intro k hk
    by_contra h
    exact hnot.2 ⟨k, hk, h⟩
  obtain ⟨k, hk, hne⟩ := hbad
  exact hne (filled_continuation_eq hi π e start (copy ω) n H havoid hinside k hk)

end Demon
end Capacity
