import Capacity.DemonBoundary
import Capacity.NaturalRestart

/-! The adaptive boundary statement and actual Poisson continuation coupling.
All finite times and all fill configurations share one probability-one event. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem UnitPoissonCountLaw.demon_fresh_closed_configuration_eq_ae
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) :
    ∀ᵐ p : E × Ω ∂ν.prod μ, ∀ n : ℕ,
      (config p.2).1 \ closure (Demon.swept (config p.2).1 π p.1 start n) =
        (config p.2).1 \ Demon.swept (config p.2).1 π p.1 start n := by
  have hties := ae_all_iff.mpr (fun n =>
    hProcess.demon_exterior_radial_injective_ae hc hd ν π hD start n)
  have hi : ∀ᵐ p : E × Ω ∂ν.prod μ, (config p.2).1.Infinite :=
    Measure.quasiMeasurePreserving_snd.ae (hProcess.ae_infinite hd)
  filter_upwards [hties, hi] with p ht hp
  exact Demon.fresh_closed_configuration_eq_of_radial_injective (config p.2).2 hp
    π p.1 start ht

theorem UnitPoissonCountLaw.demon_fill_continuation_ae
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) :
    ∀ᵐ p : E × Ω ∂ν.prod μ, ∀ (copy : Configuration d) (n H : ℕ),
      (∀ k : ℕ, 1 ≤ k → k ≤ H →
        Demon.closedFreshPath π start n ((config p.2, p.1), copy) k ∉
          closure (Demon.swept (config p.2).1 π p.1 start n)) →
      (∀ k < H, Demon.closedFreshPath π start n ((config p.2, p.1), copy) k ∈ D) →
      ∀ k ≤ H, Demon.path (config p.2).1 π p.1 start (n + k) =
        Demon.closedFreshPath π start n ((config p.2, p.1), copy) k := by
  have hi : ∀ᵐ p : E × Ω ∂ν.prod μ, (config p.2).1.Infinite :=
    Measure.quasiMeasurePreserving_snd.ae (hProcess.ae_infinite hd)
  filter_upwards [hi, hProcess.demon_fresh_closed_configuration_eq_ae hc hd ν π hD start]
    with p hp hb
  intro copy n H ha hin
  exact Demon.closed_fill_continuation_eq hp π p.1 start copy n H (hb n) ha hin

theorem UnitPoissonCountLaw.demon_restart_agreement_iff_avoids_ae
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) :
    ∀ᵐ p : E × Ω ∂ν.prod μ, ∀ (copy : Configuration d) (n H : ℕ),
      (∀ k < H, Demon.closedFreshPath π start n ((config p.2, p.1), copy) k ∈ D) →
      ((∀ k ≤ H, Demon.path (config p.2).1 π p.1 start (n + k) =
          Demon.closedFreshPath π start n ((config p.2, p.1), copy) k) ↔
        (∀ k : ℕ, 1 ≤ k → k ≤ H →
          Demon.closedFreshPath π start n ((config p.2, p.1), copy) k ∉
            closure (Demon.swept (config p.2).1 π p.1 start n))) := by
  have hi : ∀ᵐ p : E × Ω ∂ν.prod μ, (config p.2).1.Infinite :=
    Measure.quasiMeasurePreserving_snd.ae (hProcess.ae_infinite hd)
  filter_upwards [hi, hProcess.demon_fresh_closed_configuration_eq_ae hc hd ν π hD start,
    hProcess.demon_fill_continuation_ae hc hd ν π hD start] with p hp hb hcouple
  intro copy n H hin
  constructor
  · intro heq k hk hkH hmem
    rw [← heq k hkH] at hmem
    have ht : n + k = (n + k - 1) + 1 := by omega
    have hf : Demon.path (config p.2).1 π p.1 start (n + k) ∈
        (config p.2).1 \ Demon.swept (config p.2).1 π p.1 start n := by
      have h := Demon.path_succ_fresh (config p.2).2 hp π p.1 start (n + k - 1)
      rw [← ht] at h
      exact ⟨h.1, fun hn => h.2
        (Demon.swept_mono (config p.2).1 π p.1 start (by omega) hn)⟩
    have hext : Demon.path (config p.2).1 π p.1 start (n + k) ∈
        (config p.2).1 \ closure (Demon.swept (config p.2).1 π p.1 start n) :=
      (hb n).symm ▸ hf
    exact hext.2 hmem
  · exact fun ha => hcouple copy n H ha hin

end Capacity
