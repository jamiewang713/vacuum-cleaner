import Paper62.MarkedQueryTotals
import Paper62.ProtectedPlayLaw

/-! The exponential identity for predictable spatial marks along an
adaptive policy on its original Poisson configuration. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

universe u v
variable {d : ℕ} {E : Type u} {Ω : Type v} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {cfg : Ω → Configuration d} {D : Set (Space d)}

theorem marked_exponential_step (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) {mark : QueryMark d E}
    (hm : MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1})
    (θ : ℝ) (f : E × QueryHistory d n → ℝ≥0∞) (mf : Measurable f) :
    let S (v : E × Ω) := (v.1,π.history v.1 (cfg v.2) n)
    let inc (v : E × Ω) := markedIncrement D mark (S v) (π.observe n v.1 (S v).2 (cfg v.2))
    (∫⁻ v, f (S v) * countExponential θ (inc v).1 (inc v).2 ∂ν.prod μ) = ∫⁻ v, f (S v) ∂ν.prod μ := by
  intro S inc
  let := hp.isProbabilityMeasure
  let Z := E × QueryHistory d n
  let M := ν.prod μ
  let O (s : Z) := protectedSearch (unseenRegion D s.2) (π.action n s).1 (π.action n s).2
  let I (y : Z × QueryOutcome d) := markedIncrement D mark y.1
    (queryRecord (π.action n y.1).1 (π.action n y.1).2 y.2)
  let F (y : Z × QueryOutcome d) := f y.1 * countExponential θ (I y).1 (I y).2
  have ma : Measurable (fun p : Z × QueryOutcome d => π.action n p.1) := (π.measurable_action n).comp measurable_fst
  have pair : Measurable (fun y : Z × QueryOutcome d =>
      (y.1,queryRecord (π.action n y.1).1 (π.action n y.1).2 y.2)) :=
    measurable_fst.prodMk (ProtectedQuery.measurable_record ma.fst ma.snd measurable_snd)
  have mi' := (measurable_markedIncrement (mark := mark) (n := n) hD hm).comp pair
  have mi : Measurable I := mi'
  have mF : Measurable F := (mf.comp measurable_fst).mul (measurable_countExponential θ mi.fst mi.snd)
  have ms : Measurable S := measurable_fst.prodMk ((π.measurable_history hD n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd)))
  have mO {X : Type (max u v)} [MeasurableSpace X] {s : X → Z} (ms' : Measurable s)
      {q : X → Configuration d} (mq : Measurable q) : Measurable (fun x => O (s x) (q x)) :=
    measurable_protectedSearch (U := fun x => unseenRegion D (s x).2) mq
      ((measurableSet_unseenRegion hD).preimage ((ms'.snd.comp measurable_fst).prodMk measurable_snd))
      (((π.measurable_action n).comp ms').fst) (((π.measurable_action n).comp ms').snd)
  have ml : Measurable (fun y : E × Ω => (S y,O (S y) (cfg y.2))) := ms.prodMk (mO ms (hc.comp measurable_snd))
  have mr : Measurable (fun y : Z × Ω => (y.1,O y.1 (cfg y.2))) := measurable_fst.prodMk (mO measurable_fst (hc.comp measurable_snd))
  have fixed (s : Z) : (∫⁻ ω, F (s,O s (cfg ω)) ∂μ) = f s := by
    let U := unseenRegion D s.2
    have mU : MeasurableSet U := (measurableSet_unseenRegion (n := n) hD).preimage
      ((measurable_const (a := s.2)).prodMk (measurable_id (α := Space d)))
    have bU : Bornology.IsBounded U := hb.subset fun z hz => hz.1
    have sect : Measurable (Prod.mk s : Space d → Z × Space d) := measurable_const.prodMk measurable_id
    have cell := hm.preimage sect
    have mm : MeasurableSet (mark n s) := cell
    let W : PoissonWindow d := ⟨U ∩ mark n s,mU.inter mm,bU.subset inter_subset_left⟩
    have sub : W.1 ⊆ U := inter_subset_left
    have h := marked_query_exponential hp hc hd mU bU W sub (π.action n s).1 (π.action n s).2 θ
    have he (o : QueryOutcome d) : I (s,o) =
        (queryMarkedVolume W.1 (π.action n s).1 (π.action n s).2 o,queryMarkedCount W.1 o) := by
      cases o with
      | inl w => rfl
      | inr t => cases t; rfl
    have mo : Measurable (fun ω => O s (cfg ω)) := measurable_protectedSearch (U := fun _ => U) hc
      (mU.preimage measurable_snd) (measurable_const (a := (π.action n s).1)) (measurable_const (a := (π.action n s).2))
    have mi' := mi.comp ((measurable_const (a := s)).prodMk mo)
    have mw : Measurable (fun ω => countExponential θ (I (s,O s (cfg ω))).1 (I (s,O s (cfg ω))).2) :=
      measurable_countExponential θ mi'.fst mi'.snd
    simp only [F]
    rw [lintegral_const_mul _ mw]
    have hmean : (∫⁻ ω, countExponential θ (I (s,O s (cfg ω))).1 (I (s,O s (cfg ω))).2 ∂μ) = 1 := by
      simp only [he]
      exact h
    rw [hmean,mul_one]
  have law := congrArg (fun m : Measure (Z × QueryOutcome d) => ∫⁻ y, F y ∂m) (π.next_query_joint_law hp hc hD hb ν n)
  change (∫⁻ y, F y ∂M.map (fun v => (S v,O (S v) (cfg v.2)))) =
    ∫⁻ y, F y ∂((M.map S).prod μ).map (fun v => (v.1,O v.1 (cfg v.2))) at law
  rw [lintegral_map mF ml,lintegral_map mF mr,
    lintegral_prod (fun v : Z × Ω => F (v.1,O v.1 (cfg v.2))) (mF.comp mr).aemeasurable] at law
  simp only [fixed] at law
  exact law.trans (lintegral_map mf ms)

/-- For every deterministic query horizon, the original adaptive play
has the normalized exponential for its accumulated marked count and volume. -/
theorem marked_play_exponential (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] {mark : QueryMark d E}
    (hm : ∀ n, MeasurableSet {p : (E × QueryHistory d n) × Space d | p.2 ∈ mark n p.1})
    (θ : ℝ) (N : ℕ) :
    let T (v : E × Ω) := markedTotals D mark N (v.1,π.history v.1 (cfg v.2) N)
    ∫⁻ v, countExponential θ (T v).1 (T v).2 ∂ν.prod μ = 1 := by
  let := hp.isProbabilityMeasure
  induction N with
  | zero => simp [markedTotals,countExponential]
  | succ n ih =>
    let f (s : E × QueryHistory d n) := countExponential θ (markedTotals D mark n s).1 (markedTotals D mark n s).2
    have m := measurable_markedTotals hD hm n
    have mf : Measurable f := measurable_countExponential θ m.fst m.snd
    have h := π.marked_exponential_step (mark := mark) hp hc hd hD hb ν n (hm n) θ f mf
    intro T
    apply Eq.trans _ (h.trans ih)
    apply lintegral_congr
    intro v
    dsimp only [T,history]
    rw [markedTotals_snoc]
    exact countExponential_add ..

end Capacity.Paper62.ProtectedPolicy
