import Capacity.DemonResumeAgreement
import Capacity.MovingPoissonTranslation
import Capacity.DemonRestartError

/-! A shared origin Poisson configuration drives resumed demons at different
locations. Each marginal has the correct conditional continuation law. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity
namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def commonSuffix (π : Policy d D E) (n : ℕ)
    (p : (E × Record d) × Configuration d) : Path d :=
  resampledSuffix π n (p.1, translateConfiguration (p.1.2.2 n) p.2)

theorem measurable_commonSuffix (π : Policy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (commonSuffix π n) := by
  have hu : Measurable (fun p : (E × Record d) × Configuration d => p.1.2.2 n) := by
    fun_prop
  have ht : Measurable (fun p : (E × Record d) × Configuration d =>
      translateConfiguration (p.1.2.2 n) p.2) :=
    measurable_joint_translateConfiguration.comp (hu.prodMk measurable_snd)
  exact (measurable_resampledSuffix π hD n).comp (measurable_fst.prodMk ht)

theorem commonSuffix_eq_fresh_of_avoids
    (π : Policy d D E) (e : E) (n : ℕ) (r : Record d)
    (q : Configuration d) (hi : q.1.Infinite) (H : ℕ)
    (havoid : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      r.2 n + greedyPath q.1 0 k ∉ closure (history r n))
    (hinside : ∀ k < H, r.2 n + greedyPath q.1 0 k ∈ D) :
    ∀ k ≤ H, commonSuffix π n ((e, r), q) k = r.2 n + greedyPath q.1 0 k := by
  have hshift : greedyPath (translateConfiguration (r.2 n) q).1 (r.2 n) =
      fun k => r.2 n + greedyPath q.1 0 k := by
    change greedyPath ((fun y => r.2 n + y) '' q.1) (r.2 n) = _
    simpa only [add_zero] using greedyPath_translate q.2 (r.2 n) 0
  have hqi : (translateConfiguration (r.2 n) q).1.Infinite :=
    hi.image (fun _ _ _ _ h => add_left_cancel h)
  have h := resampledSuffix_eq_fresh_of_avoids π e n r
    (translateConfiguration (r.2 n) q) hqi H
    (by simpa only [hshift] using havoid) (by simpa only [hshift] using hinside)
  intro k hk
  exact (h k hk).trans (congrFun hshift k)

theorem commonSuffix_eq_fresh_of_not_failure
    (π : Policy d D E) (e : E) (n : ℕ) (r : Record d)
    (q : Configuration d) (hi : q.1.Infinite) (H : ℕ)
    (hgood : (r, greedyPath q.1 0) ∉ couplingFailureTest D n H) :
    ∀ k ≤ H, commonSuffix π n ((e, r), q) k = r.2 n + greedyPath q.1 0 k := by
  apply commonSuffix_eq_fresh_of_avoids π e n r q hi H
  · exact fun k hk hkH hm => hgood (Or.inl ⟨k, hk, hkH, hm⟩)
  · intro k hk
    by_contra hm
    exact hgood (Or.inr ⟨k, hk, hm⟩)

end Demon

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_common_resume_joint_law
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    (ν.prod μ).map (fun p : E × Ω =>
      (Demon.observation config π start n p,
        fun k => Demon.path (config p.2).1 π p.1 start (n + k))) =
    ((ν.prod μ).prod μ).map (fun p : (E × Ω) × Ω =>
      (Demon.observation config π start n p.1,
        Demon.commonSuffix π n (Demon.observation config π start n p.1, config p.2))) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let u := fun p : E × Ω => (o p).2.2 n
  have hu : Measurable u :=
    ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)).comp ho
  let X := fun p : (E × Ω) × Ω => (p.1, config p.2)
  let Y := fun p : (E × Ω) × Ω => (p.1, translateConfiguration (u p.1) (config p.2))
  have hX : Measurable X := measurable_fst.prodMk (hc.comp measurable_snd)
  have hY : Measurable Y := measurable_fst.prodMk
    (measurable_joint_translateConfiguration.comp
      ((hu.comp measurable_fst).prodMk (hc.comp measurable_snd)))
  let F := fun p : (E × Ω) × Configuration d =>
    (o p.1, Demon.resampledSuffix π n (o p.1, p.2))
  have hF : Measurable F := (ho.comp measurable_fst).prodMk
    ((Demon.measurable_resampledSuffix π hD n).comp
      ((ho.comp measurable_fst).prodMk measurable_snd))
  have hlaw : ((ν.prod μ).prod μ).map Y = ((ν.prod μ).prod μ).map X :=
    hProcess.translated_configuration_sample_law hc (ν.prod μ) hu
  calc
    _ = ((ν.prod μ).prod μ).map (fun p : (E × Ω) × Ω =>
        (o p.1, Demon.resampledSuffix π n (o p.1, config p.2))) :=
      hProcess.demon_resume_joint_law hc hd ν π hD start n
    _ = (((ν.prod μ).prod μ).map X).map F := by rw [Measure.map_map hF hX]; rfl
    _ = (((ν.prod μ).prod μ).map Y).map F := by rw [hlaw]
    _ = _ := by rw [Measure.map_map hF hY]; rfl

end Capacity
