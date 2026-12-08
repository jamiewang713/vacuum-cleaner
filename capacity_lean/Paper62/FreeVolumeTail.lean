import Paper62.Exploration
import Capacity.Subsection31Jump928
import Capacity.HistoryMeasurability

/-! The total-volume exception for a finite prefix of the ordinary Poisson walk. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Capacity.Paper62

theorem free_volume_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (start : Space d) (N : ℕ) :
    μ {z | 2*(N:ℝ) < freshVolumeSum (cfg z).1 start N} ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)*N))) := by
  let := hp.isProbabilityMeasure
  let B := {z | 2*(N:ℝ) < freshVolumeSum (cfg z).1 start N}
  have mB : MeasurableSet B := by
    simp only [B,freshVolumeSum_eq hd,Measure.real]
    apply measurableSet_lt measurable_const
    simpa only [inter_univ] using
      (measurable_local_sweptHistory_volume hc (measurable_const (a:=start)) N MeasurableSet.univ).ennreal_toReal
  let π := Demon.stay (univ : Set (Space d)) Unit
  have h := hp.demon_swept_volume_excess_tail hc hd (Measure.dirac ()) π MeasurableSet.univ start
    MeasurableSet.univ ((1-Real.log 2)*N)
  have bound : ((Measure.dirac ()).prod μ) (Prod.snd ⁻¹' B) ≤ ENNReal.ofReal (Real.exp (-((1-Real.log 2)*N))) := by
    apply (measure_mono_ae ?_).trans h
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hp.ae_infinite hd)] with p hi
    intro bad
    have vol : 2*(N:ℝ) < freshVolumeSum (cfg p.2).1 start N := bad
    rw [freshVolumeSum_eq hd,Measure.real] at vol
    refine ⟨N,?_⟩
    rw [Draft928.regionalDiscoveryCount_univ,inter_univ,
      (Demon.stay_eq_greedy (D:=univ) (cfg p.2).2 hi p.1 start N).2,pathHistory_greedyPath]
    linarith
  rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left (mB.preimage measurable_snd)] at bound
  exact bound

end Capacity.Paper62
