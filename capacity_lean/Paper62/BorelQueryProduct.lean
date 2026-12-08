import Paper62.EventualMisses
import Paper62.MissPath
import Paper62.ProtectedFiniteProduct
import Paper62.FreeProtectedLaw

/-! After the last discovery, a controller has no new random observations.
A proposed complete trace can then be tested by a single Poisson void event.
We optimize over all such traces, including for non-cylinder Borel targets. -/
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical ENNReal
namespace Capacity.Paper62

variable {d n : ℕ} {D : Set (Space d)} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {cfg : Ω → Configuration d}

abbrev RecordStream (d : ℕ) := ℕ → ProtectedQuery d

def recordPrefix (k : ℕ) (t : RecordStream d) : QueryHistory d k := fun j => t j

theorem measurable_recordPrefix (k : ℕ) : Measurable (recordPrefix (d := d) k) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply j.val

def plannedAction (t : RecordStream d) (k : ℕ) := ((t k).center,(t k).radius)

theorem measurable_plannedAction (k : ℕ) : Measurable (fun t : RecordStream d => plannedAction t k) := by
  have mk : Measurable (fun t : RecordStream d => t k) := measurable_pi_apply k
  exact (ProtectedQuery.measurable_center.comp mk).prodMk (ProtectedQuery.measurable_radius.comp mk)

def missSweep (n : ℕ) (t : RecordStream d) : Set (Space d) :=
  ⋃ k ≥ n, closedBall (t k).center (t k).radius

theorem measurableSet_missSweep {X : Type*} [MeasurableSpace X] {t : X → RecordStream d}
    (mt : Measurable t) (n : ℕ) : MeasurableSet {p : X × Space d | p.2 ∈ missSweep n (t p.1)} := by
  simp only [missSweep,mem_iUnion, ofPred_exists]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
  have mq : Measurable (fun p : X × Space d => t p.1 k) := (measurable_pi_apply k).comp (mt.comp measurable_fst)
  exact measurableSet_le (measurable_snd.dist (ProtectedQuery.measurable_center.comp mq))
    (ProtectedQuery.measurable_radius.comp mq).coe_nnreal_real

theorem measurableSet_missVoid {X : Type*} [MeasurableSpace X] {t : X → RecordStream d}
    {q : X → Configuration d} (mt : Measurable t) (mq : Measurable q) (n : ℕ) :
    MeasurableSet {x | Disjoint (q x).1 (missSweep n (t x))} := by
  have mm := measurableSet_exists_configuration mq (P := fun x w => w ∈ missSweep n (t x)) (measurableSet_missSweep mt n)
  simpa only [← Set.not_disjoint_iff,Set.compl_ofPred,not_not,Function.comp_apply] using mm.compl

def ValidMissPlan (D : Set (Space d)) (A : Set (RecordStream d)) (n : ℕ) :
    Set (QueryHistory d n × RecordStream d) :=
  {p | p.2 ∈ A ∧ recordPrefix n p.2 = p.1 ∧ ∀ k ≥ n, (p.2 k).discovery = none ∧
    (recordPrefix k p.2,plannedAction p.2 k) ∈ admissibleQueryAction D k}

theorem measurableSet_noDiscovery :
    MeasurableSet {q : ProtectedQuery d | q.discovery = none} := by
  have he : {q : ProtectedQuery d | q.discovery = none} =
      ProtectedQuery.outcome ⁻¹' range Sum.inr := by
    ext q
    cases h : q.discovery <;> simp [ProtectedQuery.outcome,h]
  rw [he]
  exact measurableSet_range_inr.preimage ProtectedQuery.measurable_outcome

theorem measurableSet_validMissPlan (hD : IsOpen D) {A : Set (RecordStream d)} (mA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (ValidMissPlan D A n) := by
  apply (mA.preimage measurable_snd).inter
  apply (measurableSet_eq_fun ((measurable_recordPrefix n).comp measurable_snd) measurable_fst).inter
  change MeasurableSet {p : QueryHistory d n × RecordStream d | ∀ k ≥ n, (p.2 k).discovery = none ∧ (recordPrefix k p.2,plannedAction p.2 k) ∈ admissibleQueryAction D k}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have mm : Measurable (fun p : QueryHistory d n × RecordStream d => (recordPrefix k p.2,plannedAction p.2 k)) :=
    ((measurable_recordPrefix k).comp measurable_snd).prodMk ((measurable_plannedAction k).comp measurable_snd)
  have mb : MeasurableSet {p : QueryHistory d n × RecordStream d | (recordPrefix k p.2,plannedAction p.2 k) ∈ admissibleQueryAction D k} := (measurableSet_admissibleQueryAction hD k).preimage mm
  have mc : MeasurableSet {p : QueryHistory d n × RecordStream d | (p.2 k).discovery = none} := measurableSet_noDiscovery.preimage ((measurable_pi_apply k).comp measurable_snd)
  exact mc.inter mb

def missReward (μ : Measure Ω) (cfg : Ω → Configuration d) (D : Set (Space d))
    (A : Set (RecordStream d)) (n : ℕ) (p : QueryHistory d n × RecordStream d) : ℝ :=
  (ValidMissPlan D A n).indicator
    (fun x => μ.real {ω | Disjoint (cfg ω).1 (unseenRegion D x.1 ∩ missSweep n x.2)}) p

theorem missReward_bounds [IsProbabilityMeasure μ] (cfg : Ω → Configuration d) (D : Set (Space d))
    (A : Set (RecordStream d)) (n : ℕ) (p : QueryHistory d n × RecordStream d) :
    missReward μ cfg D A n p ∈ Icc 0 1 := by
  by_cases h : p ∈ ValidMissPlan D A n
  · rw [missReward,indicator_of_mem h]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  · simp [missReward,h]

theorem measurable_missReward [IsProbabilityMeasure μ] (hc : Measurable cfg)
    (hD : IsOpen D) {A : Set (RecordStream d)} (mA : MeasurableSet A) (n : ℕ) :
    Measurable (missReward μ cfg D A n) := by
  let X := QueryHistory d n × RecordStream d
  have ms : MeasurableSet {p : (X × Ω) × Space d | p.2 ∈ unseenRegion D p.1.1.1 ∩ missSweep n p.1.1.2} :=
    ((measurableSet_unseenRegion hD.measurableSet).preimage (measurable_fst.fst.fst.prodMk measurable_snd)).inter
      (measurableSet_missSweep measurable_fst.snd n)
  have mv : MeasurableSet {p : X × Ω | Disjoint (cfg p.2).1 (unseenRegion D p.1.1 ∩ missSweep n p.1.2)} := by
    have mm := measurableSet_exists_configuration (hc.comp measurable_snd) (P := fun p : X × Ω => fun w => w ∈ unseenRegion D p.1.1 ∩ missSweep n p.1.2) ms
    simpa only [← Set.not_disjoint_iff,Set.compl_ofPred,not_not,Function.comp_apply] using mm.compl
  exact (measurable_measure_prodMk_left (ν := μ) mv).ennreal_toReal.indicator (measurableSet_validMissPlan hD mA n)

def missValue (μ : Measure Ω) (cfg : Ω → Configuration d) (D : Set (Space d))
    (A : Set (RecordStream d)) (n : ℕ) :=
  continuationValue univ (missReward μ cfg D A n)

instance recordStream_nonempty (d : ℕ) : Nonempty (RecordStream d) := ⟨fun _ => ⟨0,0,none⟩⟩

theorem missReward_le_value [IsProbabilityMeasure μ] (cfg : Ω → Configuration d) (D : Set (Space d))
    (A : Set (RecordStream d)) (h : QueryHistory d n) (t : RecordStream d) :
    missReward μ cfg D A n (h,t) ≤ missValue μ cfg D A n h := by
  unfold missValue continuationValue
  refine le_csSup ?_ ⟨t,mem_univ _,rfl⟩
  exact ⟨1,by rintro _ ⟨t,_,rfl⟩; exact (missReward_bounds cfg D A n _).2⟩

theorem missValue_bounds [IsProbabilityMeasure μ] (cfg : Ω → Configuration d) (D : Set (Space d))
    (A : Set (RecordStream d)) (n : ℕ) (h : QueryHistory d n) :
    missValue μ cfg D A n h ∈ Icc 0 1 := by
  obtain ⟨t⟩ := recordStream_nonempty d
  refine ⟨(missReward_bounds cfg D A n (h,t)).1.trans (missReward_le_value cfg D A h t), ?_⟩
  unfold missValue continuationValue
  refine csSup_le ⟨_,t,mem_univ _,rfl⟩ ?_
  rintro _ ⟨v,_,rfl⟩
  exact (missReward_bounds cfg D A n _).2

theorem analytic_missValue [IsProbabilityMeasure μ] (hc : Measurable cfg)
    (hD : IsOpen D) {A : Set (RecordStream d)} (mA : MeasurableSet A) (n : ℕ) :
    analyticHistoryReward (missValue μ cfg D A n) := by
  let := upgradeStandardBorel (QueryHistory d n)
  let := upgradeStandardBorel (RecordStream d)
  exact continuationValue_analytic_superlevel (fun z _ => (missReward_bounds cfg D A n z).2)
    (fun _ => ⟨Classical.arbitrary _,mem_univ _⟩)
    (fun _ => (MeasurableSet.univ.inter (measurableSet_lt measurable_const
      (measurable_missReward hc hD mA n))).analyticSet)

theorem select_missPlan [IsProbabilityMeasure μ] (hc : Measurable cfg)
    (hD : IsOpen D) {A : Set (RecordStream d)} (mA : MeasurableSet A) (n : ℕ)
    (ρ : Measure (QueryHistory d n)) [IsFiniteMeasure ρ] {ε : ℝ} (he : 0 < ε) :
    ∃ a : QueryHistory d n → RecordStream d, Measurable a ∧ ∀ᵐ h ∂ρ,
      missValue μ cfg D A n h < missReward μ cfg D A n (h,a h) + ε := by
  let := upgradeStandardBorel (QueryHistory d n)
  let := upgradeStandardBorel (RecordStream d)
  obtain ⟨a,ma,_,ha⟩ := measurable_nearOptimal_continuation ρ MeasurableSet.univ
    (g := missReward μ cfg D A n) (fun z _ => (missReward_bounds cfg D A n z).2)
    (fun _ => (MeasurableSet.univ.inter (measurableSet_lt measurable_const
      (measurable_missReward hc hD mA n))).analyticSet)
    (fun _ => Classical.arbitrary _) measurable_const (fun _ => mem_univ _) he
  exact ⟨a,ma,ha⟩

end Capacity.Paper62
end

/-! Conditional on the complete past, testing a proposed infinite string
of misses amounts to testing the remaining Poisson cloud on one Borel set. -/
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical ENNReal
namespace Capacity.Paper62

universe u v
variable {d n : ℕ} {D : Set (Space d)} {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem restrict_disjoint_iff (q : Configuration d) (U B : Set (Space d)) :
    Disjoint (restrictConfiguration U q).1 B ↔ Disjoint q.1 (U ∩ B) := by
  simp only [restrictConfiguration,Set.disjoint_left,mem_inter_iff]
  tauto

theorem ProtectedPolicy.miss_law (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ)
    {B : Set (E × QueryHistory d n)} (mB : MeasurableSet B)
    {a : E × QueryHistory d n → RecordStream d} (ma : Measurable a) :
    let S (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) n)
    (ν.prod μ).real {p | S p ∈ B ∧ Disjoint (cfg p.2).1 (unseenRegion D (S p).2 ∩ missSweep n (a (S p)))} =
      ∫ p, B.indicator (fun s => μ.real {w | Disjoint (cfg w).1 (unseenRegion D s.2 ∩ missSweep n (a s))}) (S p) ∂ν.prod μ := by
  intro S
  let := hp.isProbabilityMeasure
  let X := E × QueryHistory d n
  let M := ν.prod μ
  let T (s : X) (w : Ω) := (s, restrictConfiguration (unseenRegion D s.2) (cfg w))
  let V := {p : X × Configuration d | p.1 ∈ B ∧ Disjoint p.2.1 (missSweep n (a p.1))}
  have mV : MeasurableSet V := (mB.preimage measurable_fst).inter
    (measurableSet_missVoid (ma.comp measurable_fst) measurable_snd n)
  have mS : Measurable S := measurable_fst.prodMk ((π.measurable_history hD n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd)))
  have mT {Z : Type (max u v)} [MeasurableSpace Z] {s : Z → X} {w : Z → Ω}
      (ms : Measurable s) (mw : Measurable w) : Measurable (fun z => T (s z) (w z)) :=
    ms.prodMk (measurable_moving_restrictConfiguration (hc.comp mw)
      ((measurableSet_unseenRegion hD).preimage ((ms.snd.comp measurable_fst).prodMk measurable_snd)))
  have ml : Measurable (fun p : E × Ω => T (S p) p.2) := mT mS measurable_snd
  have mr : Measurable (fun p : X × Ω => T p.1 p.2) := mT measurable_fst measurable_snd
  have h := π.history_exterior_joint_law hp hc hD hb ν n
  change M.map (fun p => T (S p) p.2) = ((M.map S).prod μ).map (fun p => T p.1 p.2) at h
  have he := congrArg (fun m : Measure (X × Configuration d) => m V) h
  change M.map (fun p => T (S p) p.2) V = ((M.map S).prod μ).map (fun p => T p.1 p.2) V at he
  rw [Measure.map_apply ml mV,Measure.map_apply mr mV,Measure.prod_apply (mV.preimage mr)] at he
  let f (s : X) := μ {w | T s w ∈ V}
  have mf : Measurable f := measurable_measure_prodMk_left (ν := μ) (mV.preimage mr)
  have eq (s : X) : B.indicator (fun s => μ.real {w | Disjoint (cfg w).1
      (unseenRegion D s.2 ∩ missSweep n (a s))}) s = (f s).toReal := by
    by_cases hs : s ∈ B <;> simp [f,T,V,hs,restrict_disjoint_iff,Measure.real]
  simp_rw [eq]
  change _ = ∫ p, (f (S p)).toReal ∂M
  rw [← integral_map mS.aemeasurable mf.ennreal_toReal.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      mf.ennreal_toReal.aestronglyMeasurable]
  have ef (s : X) : ENNReal.ofReal (f s).toReal = f s := ENNReal.ofReal_toReal (measure_ne_top _ _)
  simp_rw [ef]
  change _ = (∫⁻ s, f s ∂M.map S).toReal
  change M ((fun p => T (S p) p.2) ⁻¹' V) = ∫⁻ s, f s ∂M.map S at he
  rw [← he]
  simp only [Measure.real,M,V,T,preimage_ofPred_eq,restrict_disjoint_iff]

end Capacity.Paper62
end

/-! Realizing a selected infinite sequence of misses by an admissible
controller on the original cloud, with a fallback off the prescribed path. -/
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical ENNReal
namespace Capacity.Paper62
variable {d n : ℕ} {D : Set (Space d)} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {cfg : Ω → Configuration d}

namespace ProtectedPolicy

def earlier {k : ℕ} (h : n ≤ k) (x : QueryHistory d k) : QueryHistory d n :=
  fun j => x (Fin.castLE h j)

theorem measurable_earlier {k : ℕ} (h : n ≤ k) : Measurable (earlier (d := d) h) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply (Fin.castLE h j)

def followAction (π : ProtectedPolicy d D E) (a : QueryHistory d n → RecordStream d)
    (k : ℕ) (p : E × QueryHistory d k) : Space d × ℝ≥0 :=
  if hk : n ≤ k then
    let b := plannedAction (a (earlier hk p.2)) k
    if (p.2,b) ∈ admissibleQueryAction D k then b else π.action k p
  else π.action k p

theorem followAction_admissible (π : ProtectedPolicy d D E) (a : QueryHistory d n → RecordStream d)
    (k : ℕ) (p : E × QueryHistory d k) :
    (p.2,π.followAction a k p) ∈ admissibleQueryAction D k := by
  by_cases h : n ≤ k
  · simp only [followAction,dif_pos h]
    split
    · assumption
    · exact π.action_admissible k p
  · simpa only [followAction,dif_neg h] using π.action_admissible k p

def followPlan (π : ProtectedPolicy d D E) (hD : IsOpen D) (a : QueryHistory d n → RecordStream d)
    (ma : Measurable a) : ProtectedPolicy d D E where
  action := π.followAction a
  measurable_action k := by
    change Measurable (fun p => π.followAction a k p)
    by_cases h : n ≤ k
    · simp only [followAction,dif_pos h]
      have mb : Measurable (fun p : E × QueryHistory d k => plannedAction (a (earlier h p.2)) k) :=
        (measurable_plannedAction k).comp (ma.comp ((measurable_earlier h).comp measurable_snd))
      exact Measurable.ite ((measurableSet_admissibleQueryAction hD k).preimage
        (measurable_snd.prodMk mb)) mb (π.measurable_action k)
    · simpa only [followAction,dif_neg h] using π.measurable_action k
  exterior_cutoff k p := by
    cases k with
    | zero => exact (π.followAction_admissible a 0 p).2
    | succ k => exact (π.followAction_admissible a (k+1) p).2.2
  next_center k p := (π.followAction_admissible a (k+1) p).1

theorem followPlan_prefix (π : ProtectedPolicy d D E) (hD : IsOpen D) (a : QueryHistory d n → RecordStream d)
    (ma : Measurable a) (e : E) (q : Configuration d) {k : ℕ} (hk : k ≤ n) :
    (π.followPlan hD a ma).history e q k = π.history e q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [history,history,ih (by omega)]
    simp only [observe,followPlan,followAction,dif_neg (show ¬n ≤ k by omega)]

theorem realize_missPlan (π : ProtectedPolicy d D E) (hD : IsOpen D) (a : QueryHistory d n → RecordStream d)
    (ma : Measurable a) (e : E) (q : Configuration d) {A : Set (RecordStream d)}
    (valid : (π.history e q n,a (π.history e q n)) ∈ ValidMissPlan D A n)
    (void : Disjoint q.1 (unseenRegion D (π.history e q n) ∩ missSweep n (a (π.history e q n)))) :
    (π.followPlan hD a ma).queryTrace e q ∈ A := by
  let h := π.history e q n
  let t := a h
  let τ := π.followPlan hD a ma
  have pref : recordPrefix n t = h := valid.2.1
  have hist (k : ℕ) (hk : n ≤ k) : τ.history e q k = recordPrefix k t := by
    induction k, hk using Nat.le_induction with
    | base => exact (π.followPlan_prefix hD a ma e q le_rfl).trans pref.symm
    | succ k hk ih =>
      have er : earlier hk (recordPrefix k t) = h := pref
      have act : τ.action k (e,recordPrefix k t) = plannedAction t k := by
        change π.followAction a k (e, recordPrefix k t) = _
        simp only [followAction,dif_pos hk,er]
        exact if_pos (valid.2.2 k hk).2
      have sub : unseenRegion D (recordPrefix k t) ⊆ unseenRegion D h := by
        rw [← pref]
        exact fun _ hx => ⟨hx.1,fun j => hx.2 (Fin.castLE hk j)⟩
      have miss : protectedSearch (unseenRegion D (recordPrefix k t)) (t k).center (t k).radius q = .inr () :=
        (protectedSearch_none_iff ..).mpr (void.mono_right (inter_subset_inter sub
          (subset_iUnion₂_of_subset k hk (Subset.refl _))))
      have obs : τ.observe k e (recordPrefix k t) q = t k := by
        simp only [observe,act,plannedAction,miss]
        have hz : (t k).discovery = none := (valid.2.2 k hk).1
        cases he : t k with
        | mk c r w => simp only [he] at hz; cases hz; rfl
      rw [history,ih,obs]
      funext j
      refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [recordPrefix]
  have eq : τ.queryTrace e q = t := by
    funext k
    let j : Fin (n+k+1) := ⟨k,by omega⟩
    exact (τ.history_apply_trace e q (n+k+1) j).symm.trans (congrFun (hist (n+k+1) (by omega)) j)
  change τ.queryTrace e q ∈ A
  rw [eq]
  exact valid.1

end ProtectedPolicy

def localTraceSupremum (μ : Measure Ω) (cfg : Ω → Configuration d) (D : Set (Space d))
    (η : Measure E) (A : Set (RecordStream d)) : ℝ :=
  sSup (range fun τ : ProtectedPolicy d D E =>
    (η.prod μ).real {p | τ.queryTrace p.1 (cfg p.2) ∈ A})

end Capacity.Paper62
end

/-! The value of the selected plans is bounded by the true infinite-horizon
supremum over admissible local policies, without swapping suprema and limits. -/
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal Classical ENNReal
namespace Capacity.Paper62
variable {d n : ℕ} {D : Set (Space d)} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem missBound_integrable {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    {f : X → ℝ} (mf : AEMeasurable f ρ) (hf : ∀ x, f x ∈ Icc 0 1) : Integrable f ρ :=
  (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2)

theorem protectedStrategyValue_miss_le (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (he : Dᶜ.Nonempty)
    (ν : Measure E) [IsProbabilityMeasure ν] {A : Set (RecordStream d)} (mA : MeasurableSet A) (n : ℕ) :
    protectedStrategyValue μ cfg D ν (missValue μ cfg D A n) ≤ localTraceSupremum μ cfg D ν A := by
  let := hp.isProbabilityMeasure
  let := exists_protectedPolicy (E := E) he
  apply csSup_le (range_nonempty _)
  rintro _ ⟨π,rfl⟩
  let M := ν.prod μ
  let H (p : E × Ω) := π.history p.1 (cfg p.2) n
  have mh : Measurable H := (π.measurable_history hD.measurableSet n).comp
    (measurable_fst.prodMk (hc.comp measurable_snd))
  by_contra! h
  let ε := (π.expectedReward μ cfg ν (missValue μ cfg D A n) - localTraceSupremum μ cfg D ν A)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  obtain ⟨a,ma,ha⟩ := select_missPlan (μ := μ) hc hD mA n (M.map H) hε
  let τ := π.followPlan hD a ma
  let f (p : E × Ω) := missReward μ cfg D A n (H p,a (H p))
  have mf : Measurable f := (measurable_missReward hc hD mA n).comp (mh.prodMk (ma.comp mh))
  have fi : Integrable f M := missBound_integrable M mf.aemeasurable (fun _ => missReward_bounds cfg D A n _)
  have vi : Integrable (fun p => missValue μ cfg D A n (H p)) M := missBound_integrable M
    (((analytic_missValue hc hD mA n).aemeasurable (M.map H)).comp_aemeasurable mh.aemeasurable)
    (fun _ => missValue_bounds cfg D A n _)
  have hi := integral_mono_ae vi (fi.add (integrable_const ε))
    ((ae_of_ae_map mh.aemeasurable ha).mono fun _ hx => hx.le)
  change π.expectedReward μ cfg ν (missValue μ cfg D A n) ≤ ∫ p, f p + ε ∂M at hi
  rw [integral_add fi (integrable_const ε),integral_const,probReal_univ,one_smul] at hi
  let B := {s : E × QueryHistory d n | (s.2,a s.2) ∈ ValidMissPlan D A n}
  have mB : MeasurableSet B := (measurableSet_validMissPlan hD mA n).preimage
    (measurable_snd.prodMk (ma.comp measurable_snd))
  have hl := π.miss_law hp hc hD.measurableSet hb ν n mB (ma.comp measurable_snd)
  have hm : (∫ p, f p ∂M) ≤ M.real {p | τ.queryTrace p.1 (cfg p.2) ∈ A} := by
    refine le_trans (le_of_eq ?_) (hl.symm.le.trans (measureReal_mono ?_))
    · apply integral_congr_ae
      filter_upwards with p
      by_cases hv : (H p,a (H p)) ∈ ValidMissPlan D A n <;>
        simp [B,f,missReward,indicator,H] at hv ⊢
    · exact fun p hp' => π.realize_missPlan hD a ma p.1 (cfg p.2) hp'.1 hp'.2
  have hs : M.real {p | τ.queryTrace p.1 (cfg p.2) ∈ A} ≤ localTraceSupremum μ cfg D ν A :=
    le_csSup (show BddAbove (range fun σ : ProtectedPolicy d D E =>
      M.real {p | σ.queryTrace p.1 (cfg p.2) ∈ A}) from
      ⟨1,by rintro _ ⟨σ,rfl⟩; exact measureReal_le_one⟩) (mem_range_self τ)
  dsimp [ε] at hi
  linarith

end Capacity.Paper62
end

/-! Proposition 7.2 for arbitrary Borel events of the entire record
stream. No interchange of a strategy supremum and a decreasing limit is
needed. The finite reduction conditions on no further discoveries. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped NNReal Classical ENNReal
namespace Capacity.Paper62

variable {d n : ℕ} {Ω E F ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {cfg : Ω → Configuration d}

def projectRecords (D : Set (Space d)) (t : RecordStream d) : RecordStream d := fun k => (t k).project D

theorem measurable_projectRecords {D : Set (Space d)} (mD : MeasurableSet D) :
    Measurable (projectRecords D) := measurable_pi_lambda _ fun k =>
  (ProtectedQuery.measurable_project mD).comp (measurable_pi_apply k)

theorem ProtectedPolicy.valid_projected_miss {D V : Set (Space d)} (π : ProtectedPolicy d D E)
    (hs : V ⊆ D) (e : E) (q : Configuration d) {A : Set (RecordStream d)}
    (ha : projectRecords V (π.queryTrace e q) ∈ A)
    (hm : ∀ k ≥ n, (π.queryTrace e q k).discovery = none) :
    (projectedHistory V (π.history e q n),projectRecords V (π.queryTrace e q)) ∈ ValidMissPlan V A n := by
  have pref (k : ℕ) : recordPrefix k (projectRecords V (π.queryTrace e q)) =
      projectedHistory V (π.history e q k) := by
    funext j; simp only [recordPrefix,projectRecords,projectedHistory,π.history_apply_trace]
  refine ⟨ha,pref n,fun k hk => ⟨?_,?_⟩⟩
  · simp [projectRecords,ProtectedQuery.project,hm k hk]
  · change (recordPrefix k (projectRecords V (π.queryTrace e q)),
      ((π.queryTrace e q k).center,(π.queryTrace e q k).radius)) ∈ _
    rw [pref,π.miss_action e q k (hm k hk)]
    exact admissible_projected_action hs (π.action_admissible k (e,π.history e q k))

theorem missReward_product_bound (hp : UnitPoissonCountLaw μ cfg)
    (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i)) (hb : ∀ i, Bornology.IsBounded (D i))
    (hdj : (univ : Set ι).PairwiseDisjoint D)
    (A : ι → Set (RecordStream d)) (h : QueryHistory d n) (t : RecordStream d)
    (ha : ∀ i, (projectedHistory (D i) h,projectRecords (D i) t) ∈ ValidMissPlan (D i) (A i) n) :
    μ.real {w | Disjoint (cfg w).1 (unseenRegion (⋃ i ∈ (Finset.univ : Finset ι), D i) h ∩ missSweep n t)} ≤
      ∏ i, missValue μ cfg (D i) (A i) n (projectedHistory (D i) h) := by
  let := hp.isProbabilityMeasure
  let U (i : ι) := unseenRegion (D i) (projectedHistory (D i) h) ∩ missSweep n t
  have sub (i : ι) : U i ⊆ D i := fun _ hx => hx.1.1
  have mU (i : ι) : MeasurableSet (U i) :=
    ((measurableSet_unseenRegion (hD i).measurableSet).preimage (measurable_const.prodMk measurable_id)).inter
      (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => measurableSet_closedBall)
  have split : unseenRegion (⋃ i ∈ (Finset.univ : Finset ι), D i) h ∩ missSweep n t = ⋃ i, U i := by
    ext w
    constructor
    · rintro ⟨⟨hD',h'⟩,ht⟩
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hD'
      exact mem_iUnion.mpr ⟨i,⟨hi,h'⟩,ht⟩
    · intro hw
      obtain ⟨i,⟨hi,h'⟩,ht⟩ := mem_iUnion.mp hw
      exact ⟨⟨mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩,h'⟩,ht⟩
  rw [split,protected_void_product hp U mU (fun i => (hb i).subset (sub i))
    (fun i hi j hj hij => (hdj hi hj hij).mono (sub i) (sub j))]
  refine Finset.prod_le_prod (fun _ _ => measureReal_nonneg) (fun i _ => ?_)
  apply le_trans _ (missReward_le_value cfg (D i) (A i) _ (projectRecords (D i) t))
  rw [missReward,indicator_of_mem (ha i)]
  exact le_rfl


set_option maxHeartbeats 1200000 in
/-- The Borel product bound for a parent searching the union of the regions.
The local optimization permits arbitrary independent seed laws. -/
theorem protected_borel_query_product (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg) (hd : 0 < d)
    (D : ι → Set (Space d)) (hD : ∀ i, IsOpen (D i)) (hb : ∀ i, Bornology.IsBounded (D i))
    (hdj : (univ : Set ι).PairwiseDisjoint D)
    (π : ProtectedPolicy d (⋃ i ∈ (Finset.univ : Finset ι), D i) E)
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Measure F) [IsProbabilityMeasure η]
    (A : ι → Set (RecordStream d)) (mA : ∀ i, MeasurableSet (A i)) :
    (ν.prod μ).real {p | ∀ i, projectRecords (D i) (π.queryTrace p.1 (cfg p.2)) ∈ A i} ≤
      ∏ i, localTraceSupremum μ cfg (D i) η (A i) := by
  let := hp.isProbabilityMeasure
  let M := ν.prod μ
  let V := ⋃ i ∈ (Finset.univ : Finset ι), D i
  have mv : MeasurableSet V := Finset.univ.measurableSet_biUnion fun i _ => (hD i).measurableSet
  have bv : Bornology.IsBounded V := (Bornology.isBounded_biUnion_finset _).mpr fun i _ => hb i
  let tr (p : E × Ω) := π.queryTrace p.1 (cfg p.2)
  let J (n : ℕ) := {p | (∀ i, projectRecords (D i) (tr p) ∈ A i) ∧ ∀ k ≥ n, (tr p k).discovery = none}
  have mono : Monotone J := fun _ _ h _ hp' => ⟨hp'.1,fun k hk => hp'.2 k (h.trans hk)⟩
  have eq : {p | ∀ i, projectRecords (D i) (tr p) ∈ A i} = ⋃ n, J n := by
    ext p
    constructor
    · intro hp'
      obtain ⟨n,hn⟩ := π.eventually_misses bv p.1 (cfg p.2)
      exact mem_iUnion.mpr ⟨n,hp',hn⟩
    · intro hp'
      obtain ⟨n,hn⟩ := mem_iUnion.mp hp'
      exact hn.1
  change M.real {p | ∀ i, projectRecords (D i) (tr p) ∈ A i} ≤ _
  rw [eq]
  have lim : Tendsto (fun n => M.real (J n)) atTop (nhds (M.real (⋃ n, J n))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top M _)).tendsto.comp (tendsto_measure_iUnion_atTop mono)
  apply le_of_tendsto lim
  refine Eventually.of_forall fun n => ?_
  let S (p : E × Ω) := (p.1,π.history p.1 (cfg p.2) n)
  let a := π.missPath n
  let B := {s : E × QueryHistory d n | ∀ i, (projectedHistory (D i) s.2,projectRecords (D i) (a s))
      ∈ ValidMissPlan (D i) (A i) n}
  have ma : Measurable a := π.measurable_missPath n
  have mB : MeasurableSet B := by
    simp only [B,ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_validMissPlan (hD i) (mA i) n).preimage
      (((measurable_projectedHistory (hD i).measurableSet).comp measurable_snd).prodMk
        ((measurable_projectRecords (hD i).measurableSet).comp ma))
  have sub (i : ι) : D i ⊆ V := fun _ hx => mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hx⟩
  have incl : J n ⊆ {p | S p ∈ B ∧ Disjoint (cfg p.2).1
      (unseenRegion V (S p).2 ∩ missSweep n (a (S p)))} := by
    intro p hx
    have ea : a (S p) = tr p := π.missPath_of_no_discoveries n p.1 (cfg p.2) hx.2
    refine ⟨fun i => ?_,?_⟩
    · change (projectedHistory (D i) (S p).2,projectRecords (D i) (a (S p))) ∈ _
      rw [ea]
      exact π.valid_projected_miss (sub i) p.1 (cfg p.2) (hx.1 i) hx.2
    · rw [ea]
      exact π.disjoint_of_no_discoveries n p.1 (cfg p.2) hx.2
  apply (measureReal_mono (μ := M) incl).trans
  rw [π.miss_law hp hc mv bv ν n mB ma]
  let v (i : ι) := missValue μ cfg (D i) (A i) n
  have av (i : ι) : analyticHistoryReward (v i) := analytic_missValue hc (hD i) (mA i) n
  have bounds (i : ι) (x : QueryHistory d n) : v i x ∈ Icc 0 1 := missValue_bounds cfg (D i) (A i) n x
  have he (i : ι) := exterior_nonempty_of_bounded hd (hb i)
  have finite := protected_finite_reward_product hp hc hd Finset.univ D hD hb (by simpa using hdj) π ν η n v av bounds
  apply le_trans _ (finite.trans (Finset.prod_le_prod
    (fun i _ => protectedStrategyValue_nonneg cfg (he i) η (bounds i))
    (fun i _ => protectedStrategyValue_miss_le hp hc (hD i) (hb i) (he i) η (mA i) n)))
  let X (i : ι) (p : E × Ω) := projectedHistory (D i) (S p).2
  have mx (i : ι) : Measurable (X i) := (measurable_projectedHistory (hD i).measurableSet).comp
    ((π.measurable_history mv n).comp (measurable_fst.prodMk (hc.comp measurable_snd)))
  let f (p : E × Ω) := ∏ i, v i (X i p)
  have mf : AEMeasurable f M := Finset.univ.aemeasurable_fun_prod fun i _ =>
    ((av i).aemeasurable (M.map (X i))).comp_aemeasurable (mx i).aemeasurable
  have bf (p : E × Ω) : f p ∈ Icc 0 1 := ⟨Finset.prod_nonneg fun i _ => (bounds i _).1,
    Finset.prod_le_one (fun i _ => (bounds i _).1) (fun i _ => (bounds i _).2)⟩
  let g (s : E × QueryHistory d n) := μ.real {w | Disjoint (cfg w).1 (unseenRegion V s.2 ∩ missSweep n (a s))}
  change (∫ p, B.indicator g (S p) ∂M) ≤ ∫ p, f p ∂M
  have gn : ∀ p, 0 ≤ B.indicator g (S p) := fun p => indicator_nonneg (fun _ _ => measureReal_nonneg) _
  apply integral_mono_of_nonneg (Eventually.of_forall gn) (missBound_integrable M mf bf)
  refine Eventually.of_forall fun p => ?_
  change B.indicator g (S p) ≤ f p
  by_cases hs : S p ∈ B
  · rw [indicator_of_mem hs]
    exact missReward_product_bound hp D hD hb hdj A (S p).2 (a (S p)) hs
  · rw [indicator_of_notMem hs]
    exact (bf p).1

end Capacity.Paper62