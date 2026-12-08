import Paper62.EscapeCoupling
import Paper62.ProtectedPlayLaw

/-! The entire finite continuation after a protected history can be
sampled using an independent cloud, conditionally on the seed and all
the completed records. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d n : ℕ} {E : Type*} [MeasurableSpace E] {D : Set (Space d)}

theorem unseenRegion_continueFrom_subset (π : ProtectedPolicy d D E) (e : E) (h : QueryHistory d n)
    (q : Configuration d) (k : ℕ) : unseenRegion D (π.continueFrom e h q k) ⊆ unseenRegion D h := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (unseenRegion_snoc D _ _ ▸ sdiff_subset).trans ih

theorem continueFrom_restrict (π : ProtectedPolicy d D E) (e : E) (h : QueryHistory d n)
    (q : Configuration d) (k : ℕ) :
    π.continueFrom e h (restrictConfiguration (unseenRegion D h) q) k = π.continueFrom e h q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [continueFrom,ih,observe]
    congr 2
    let g := π.continueFrom e h q k
    let a := π.action (n+k) (e,g)
    apply protectedSearch_local _ _ _ q _ _ le_rfl
    intro y hy
    exact ⟨fun hyq => ⟨hyq,π.unseenRegion_continueFrom_subset e h q k hy.1⟩,fun hyq => hyq.1⟩

private theorem measurable_restrict_after_history {X : Type*} [MeasurableSpace X] {h : X → QueryHistory d n}
    {q : X → Configuration d} (hD : MeasurableSet D) (mh : Measurable h) (mq : Measurable q) :
    Measurable (fun x => restrictConfiguration (unseenRegion D (h x)) (q x)) :=
  measurable_moving_restrictConfiguration mq ((measurableSet_unseenRegion hD).preimage ((mh.comp measurable_fst).prodMk measurable_snd))

theorem continuation_event_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (π : ProtectedPolicy d D E) (hD : MeasurableSet D)
    (hb : Bornology.IsBounded D) (ν : Measure E) [IsProbabilityMeasure ν] (n H : ℕ)
    {B : Set ((E × QueryHistory d n) × QueryHistory d (n+H))} (mB : MeasurableSet B) :
    let M := ν.prod μ
    let S (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) n)
    M {p | (S p,π.history p.1 (cfg p.2) (n+H)) ∈ B} =
      ∫⁻ s, μ {ω | (s,π.continueFrom s.1 s.2 (cfg ω) H) ∈ B} ∂M.map S := by
  intro M S
  let := hp.isProbabilityMeasure
  let Z := E × QueryHistory d n
  let R (s : Z) (q : Configuration d) := restrictConfiguration (unseenRegion D s.2) q
  let T (p : Z × Configuration d) := (p.1,π.continueFrom p.1.1 p.1.2 p.2 H)
  have mT : Measurable T := measurable_fst.prodMk (π.measurable_continueFrom hD n H)
  have mS : Measurable S := measurable_fst.prodMk ((π.measurable_history hD n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd)))
  have ml : Measurable (fun p : E × Ω => (S p,R (S p) (cfg p.2))) :=
    mS.prodMk (measurable_restrict_after_history hD mS.snd (hc.comp measurable_snd))
  have mr : Measurable (fun p : Z × Ω => (p.1,R p.1 (cfg p.2))) :=
    measurable_fst.prodMk (measurable_restrict_after_history hD measurable_fst.snd (hc.comp measurable_snd))
  have law := π.history_exterior_joint_law hp hc hD hb ν n
  change M.map (fun p => (S p,R (S p) (cfg p.2))) = ((M.map S).prod μ).map (fun p => (p.1,R p.1 (cfg p.2))) at law
  have he := congrArg (fun m : Measure (Z × Configuration d) => m (T ⁻¹' B)) law
  rw [Measure.map_apply ml (mB.preimage mT),Measure.map_apply mr (mB.preimage mT),
    Measure.prod_apply ((mB.preimage mT).preimage mr)] at he
  simpa only [preimage,mem_ofPred_eq,T,R,continueFrom_restrict,S,continueFrom_history] using he

end Capacity.Paper62.ProtectedPolicy
