import Paper62.ProtectedPlay
import Paper62.ProtectedSearchExterior
import Paper62.ProtectedQueryMixture

/-! Conditional Poisson law after arbitrary finite adaptive protected play.
The actual play uses a single fixed cloud and an independent external seed.
The comparison retains that seed and every completed query record. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}

private def remaining {n : ℕ} (s : E × QueryHistory d n) (q : Configuration d) :=
  restrictConfiguration (unseenRegion D s.2) q

private def advance (π : ProtectedPolicy d D E) {n : ℕ} (s : E × QueryHistory d n) (q : Configuration d) :
    E × QueryHistory d (n+1) := (s.1,Fin.snoc s.2 (π.observe n s.1 s.2 q))

private theorem mremaining {X : Type*} [MeasurableSpace X] {n : ℕ} (hD : MeasurableSet D)
    {s : X → E × QueryHistory d n} {q : X → Configuration d} (hs : Measurable s) (hq : Measurable q) :
    Measurable (fun x => remaining (D := D) (s x) (q x)) :=
  measurable_moving_restrictConfiguration hq ((measurableSet_unseenRegion hD).preimage
    ((hs.snd.comp measurable_fst).prodMk measurable_snd))

private theorem madvance {X : Type*} [MeasurableSpace X] {n : ℕ} (π : ProtectedPolicy d D E) (hD : MeasurableSet D)
    {s : X → E × QueryHistory d n} {q : X → Configuration d} (hs : Measurable s) (hq : Measurable q) :
    Measurable (fun x => advance π (s x) (q x)) := by
  have m := (π.measurable_observe hD n).comp (hs.prodMk hq)
  simp only [Function.comp_def] at m
  exact hs.fst.prodMk (measurable_snoc_history hs.snd m)

private theorem advance_restrict {n : ℕ} (π : ProtectedPolicy d D E)
    (s : E × QueryHistory d n) (q : Configuration d) :
    advance π s (remaining (D := D) s q) = advance π s q := by
  simp only [advance,observe,remaining,search_restrict_unseen]

private theorem remaining_advance {n : ℕ} (π : ProtectedPolicy d D E)
    (s : E × QueryHistory d n) (q v : Configuration d) :
    remaining (D := D) (advance π s q) (remaining (D := D) s v) =
      remaining (D := D) (advance π s q) v :=
  restrict_unseen_snoc D s.2 _ v

private theorem fixed_past_refresh.{v,u} {E : Type v} [MeasurableSpace E] {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    {n : ℕ} (s : E × QueryHistory d n) :
    μ.map (fun w => (advance π s (cfg w),remaining (D := D) (advance π s (cfg w)) (cfg w))) =
      (μ.prod μ).map (fun p : Ω × Ω =>
        (advance π s (cfg p.1),remaining (D := D) (advance π s (cfg p.1)) (cfg p.2))) := by
  let U := unseenRegion D s.2
  let a := π.action n s
  let O := protectedSearch U a.1 a.2
  have hU : MeasurableSet U := (measurableSet_unseenRegion hD).preimage
    (measurable_const (a := s.2) |>.prodMk measurable_id)
  have hbounded : Bornology.IsBounded U := hb.subset (fun _ hz => hz.1)
  let F (p : QueryOutcome d × Configuration d) : (E × QueryHistory d (n+1)) × Configuration d :=
    ((s.1,Fin.snoc s.2 (queryRecord a.1 a.2 p.1)),p.2)
  have mF : Measurable F := (measurable_const.prodMk (measurable_snoc_history measurable_const
    (ProtectedQuery.measurable_record measurable_const measurable_const measurable_fst))).prodMk measurable_snd
  have mO : Measurable O := measurable_protectedSearch (U := fun _ => U) measurable_id
    (hU.preimage measurable_snd) measurable_const measurable_const
  have mres {X : Type u} [MeasurableSpace X] {v : X → QueryOutcome d} {q : X → Configuration d}
      (hv : Measurable v) (hq : Measurable q) : Measurable (fun x => queryExterior U a.1 a.2 (v x) (q x)) :=
    measurable_moving_restrictConfiguration hq ((hU.preimage measurable_snd).diff
      (measurableSet_le (measurable_snd.dist measurable_const) (((measurable_queryRadius a.1 a.2).comp hv).comp measurable_fst)))
  have m1 : Measurable (fun w => (O (cfg w),queryExterior U a.1 a.2 (O (cfg w)) (cfg w))) :=
    (mO.comp hc).prodMk (mres (mO.comp hc) hc)
  have m2 : Measurable (fun p : Ω × Ω => (O (cfg p.1),queryExterior U a.1 a.2 (O (cfg p.1)) (cfg p.2))) :=
    ((mO.comp hc).comp measurable_fst).prodMk (mres ((mO.comp hc).comp measurable_fst) (hc.comp measurable_snd))
  have he := congrArg (Measure.map F) (protectedSearch_exterior_joint_law hp hc hU hbounded a.1 a.2)
  change (μ.map _).map F = ((μ.prod μ).map _).map F at he
  rw [Measure.map_map mF m1,Measure.map_map mF m2] at he
  have heq (q v : Configuration d) : F (O q,queryExterior U a.1 a.2 (O q) v) =
      (advance π s q,remaining (D := D) (advance π s q) v) := by
    refine Prod.ext ?_ ?_
    · rfl
    change restrictConfiguration _ v = restrictConfiguration (unseenRegion D (Fin.snoc s.2 (queryRecord a.1 a.2 (O q)))) v
    rw [unseenRegion_snoc]
    cases O q <;> rfl
  exact (Measure.map_congr (Filter.Eventually.of_forall fun w => (heq (cfg w) _).symm)).trans
    (he.trans (Measure.map_congr (Filter.Eventually.of_forall fun p => heq (cfg p.1) _)))

/-- The joint law of the seed, all n completed records, and the unexamined
points. The right hand side draws a fresh independent Poisson cloud and
restricts it to the precise region left by those same records. -/
theorem history_exterior_joint_law (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    let M := ν.prod μ
    let S (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) n)
    M.map (fun p => (S p,restrictConfiguration (unseenRegion D (S p).2) (cfg p.2))) =
      ((M.map S).prod μ).map (fun p => (p.1,restrictConfiguration (unseenRegion D p.1.2) (cfg p.2))) := by
  let := hp.isProbabilityMeasure
  let M := ν.prod μ
  let S (m : ℕ) (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) m)
  have mS (m) : Measurable (S m) := measurable_fst.prodMk
    ((π.measurable_history hD m).comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  change M.map (fun p => (S n p,remaining (D := D) (S n p) (cfg p.2))) =
    ((M.map (S n)).prod μ).map (fun p => (p.1,remaining (D := D) p.1 (cfg p.2)))
  induction n with
  | zero =>
    let f (e : E) : E × QueryHistory d 0 := (e,Fin.elim0)
    have mf : Measurable f := measurable_id.prodMk measurable_const
    have hfst : M.map Prod.fst = ν := (measurePreserving_fst (μ := ν) (ν := μ)).map_eq
    have h0 : M.map (S 0) = ν.map f := by
      change M.map (f ∘ Prod.fst) = _
      rw [← Measure.map_map mf measurable_fst,hfst]
    have hp0 : ((ν.map f).prod μ) = M.map (Prod.map f id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map ν μ mf measurable_id
    have mg : Measurable (fun p : (E × QueryHistory d 0) × Ω => (p.1,remaining (D := D) p.1 (cfg p.2))) :=
      measurable_fst.prodMk (mremaining hD measurable_fst (hc.comp measurable_snd))
    rw [h0,hp0,Measure.map_map mg (mf.prodMap measurable_id)]
    rfl
  | succ n ih =>
    let Z := E × QueryHistory d n
    let Z' := E × QueryHistory d (n+1)
    let f (p : Z × Ω) := advance π p.1 (cfg p.2)
    let g (p : Z × Ω) := remaining (D := D) (f p) (cfg p.2)
    let r (p : Z' × Ω) := remaining (D := D) p.1 (cfg p.2)
    have mf : Measurable f := madvance π hD measurable_fst (hc.comp measurable_snd)
    have mg : Measurable g := mremaining hD mf (hc.comp measurable_snd)
    have mr : Measurable r := mremaining hD measurable_fst (hc.comp measurable_snd)
    let H (p : Z × Configuration d) := (advance π p.1 p.2,remaining (D := D) (advance π p.1 p.2) p.2)
    have ma : Measurable (fun p : Z × Configuration d => advance π p.1 p.2) := madvance π hD measurable_fst measurable_snd
    have mH : Measurable H := ma.prodMk (mremaining hD ma measurable_snd)
    have h := congrArg (Measure.map H) ih
    have ml : Measurable (fun p : E × Ω => (S n p,remaining (D := D) (S n p) (cfg p.2))) :=
      (mS n).prodMk (mremaining hD (mS n) (hc.comp measurable_snd))
    have mr' : Measurable (fun p : Z × Ω => (p.1,remaining (D := D) p.1 (cfg p.2))) :=
      measurable_fst.prodMk (mremaining hD measurable_fst (hc.comp measurable_snd))
    rw [Measure.map_map mH ml,Measure.map_map mH mr'] at h
    have hh (s : Z) (q : Configuration d) : H (s,remaining (D := D) s q) =
        (advance π s q,remaining (D := D) (advance π s q) q) := by
      simp only [H,advance_restrict,remaining_advance]
    have hpair : M.map (fun p => (S (n+1) p,remaining (D := D) (S (n+1) p) (cfg p.2))) =
        ((M.map (S n)).prod μ).map (fun p => (f p,g p)) :=
      (Measure.map_congr (Filter.Eventually.of_forall fun p => (hh (S n p) (cfg p.2)).symm)).trans
        (h.trans (Measure.map_congr (Filter.Eventually.of_forall fun p => hh p.1 (cfg p.2))))
    have mnext : Measurable (fun p : E × Ω => (S (n+1) p,remaining (D := D) (S (n+1) p) (cfg p.2))) :=
      (mS _).prodMk (mremaining hD (mS _) (hc.comp measurable_snd))
    have hnext := congrArg (Measure.map (Prod.fst : Z' × Configuration d → Z')) hpair
    rw [Measure.map_map measurable_fst mnext,Measure.map_map measurable_fst (mf.prodMk mg)] at hnext
    change M.map (S (n+1)) = ((M.map (S n)).prod μ).map f at hnext
    rw [hnext]
    exact hpair.trans (mix_query_refresh (M.map (S n)) μ f g r mf mg mr (fixed_past_refresh hp hc π hD hb))

/-- The actual next outcome with its full past has the law obtained by
sampling one independent cloud at the controller's already chosen action. -/
theorem next_query_joint_law (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    let M := ν.prod μ
    let S (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) n)
    let O (s : E × QueryHistory d n) := protectedSearch (unseenRegion D s.2) (π.action n s).1 (π.action n s).2
    M.map (fun p => (S p,O (S p) (cfg p.2))) =
      ((M.map S).prod μ).map (fun p => (p.1,O p.1 (cfg p.2))) := by
  intro M S O
  let Z := E × QueryHistory d n
  have ms : Measurable S := measurable_fst.prodMk
    ((π.measurable_history hD n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  let H (p : Z × Configuration d) := (p.1,O p.1 p.2)
  have ma : Measurable (fun p : Z × Configuration d => π.action n p.1) := (π.measurable_action n).comp measurable_fst
  have mh : Measurable H := measurable_fst.prodMk (measurable_protectedSearch
    (U := fun p : Z × Configuration d => unseenRegion D p.1.2) measurable_snd
    ((measurableSet_unseenRegion hD).preimage ((measurable_snd.comp measurable_fst.fst).prodMk measurable_snd)) ma.fst ma.snd)
  have h := congrArg (Measure.map H) (π.history_exterior_joint_law hp hc hD hb ν n)
  change (M.map (fun p => (S p,remaining (D := D) (S p) (cfg p.2)))).map H =
    (((M.map S).prod μ).map (fun p => (p.1,remaining (D := D) p.1 (cfg p.2)))).map H at h
  have ml : Measurable (fun p : E × Ω => (S p,remaining (D := D) (S p) (cfg p.2))) :=
    ms.prodMk (mremaining hD ms (hc.comp measurable_snd))
  have mr : Measurable (fun p : Z × Ω => (p.1,remaining (D := D) p.1 (cfg p.2))) :=
    measurable_fst.prodMk (mremaining hD measurable_fst (hc.comp measurable_snd))
  rw [Measure.map_map mh ml,Measure.map_map mh mr] at h
  have he (s : Z) (q : Configuration d) : H (s,remaining (D := D) s q) = (s,O s q) :=
    Prod.ext rfl (search_restrict_unseen _ _ _ q)
  exact (Measure.map_congr (Filter.Eventually.of_forall fun p => (he (S p) (cfg p.2)).symm)).trans
    (h.trans (Measure.map_congr (Filter.Eventually.of_forall fun p => he p.1 (cfg p.2))))

end Capacity.Paper62.ProtectedPolicy
