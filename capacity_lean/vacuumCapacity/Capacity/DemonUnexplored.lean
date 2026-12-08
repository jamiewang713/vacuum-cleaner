import Capacity.DemonCoupling
import Capacity.UnexploredPoissonLaw

/-! An untouched open window retains its Poisson law on every demon-prefix
event. The demon's seed is fixed in this theorem; its strategy may depend on
the entire observed record. The spatial factorization is derived by erasure. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity
namespace Demon

variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem history_observed (n : ℕ) (r : Record d) :
    history (observed n r) n = history r n := by
  apply history_congr
  · intro k hk
    simp [observed, hk]
  · intro k hk
    simp [observed, min_eq_left hk]

theorem measurableSet_disjoint_history {F : Set (Space d)}
    (hF : MeasurableSet F) (n : ℕ) :
    MeasurableSet {r : Record d | Disjoint F (history r n)} := by
  induction n with
  | zero =>
      simpa only [history, disjoint_singleton_right, Set.preimage, Set.compl_def,
        mem_ofPred_eq] using
        (hF.preimage ((measurable_pi_apply 0).comp measurable_snd)).compl
  | succ n ih =>
      have hx : Measurable (fun r : Record d => r.2 (n + 1)) := by fun_prop
      have hc : Measurable (fun r : Record d => r.1 n) := by fun_prop
      simpa only [history, disjoint_union_right, disjoint_singleton_right,
        Set.preimage, Set.compl_def, Set.inter_def, mem_ofPred_eq] using
        ih.inter ((hF.preimage hx).compl.inter
          ((hF.preimage hc).compl.inter
            (measurableSet_disjoint_moving_step_ball F hc hx)))

theorem closed_searchBall_subset_closure_swept
    (S : Set (Space d)) (π : Policy d D E) (e : E) (start : Space d)
    {k n : ℕ} (hkn : k < n) :
    closedBall (center π k e (record S π e start k))
      (dist (center π k e (record S π e start k)) (path S π e start (k + 1))) ⊆
        closure (swept S π e start n) := by
  let c := center π k e (record S π e start k)
  let x := path S π e start (k + 1)
  have hball : ball c (dist c x) ⊆ swept S π e start n := by
    intro z hz
    apply swept_mono S π e start hkn
    rw [swept_succ]
    exact Or.inr (Or.inr (Or.inr hz))
  by_cases hr : dist c x = 0
  · have hcx : c = x := dist_eq_zero.mp hr
    change closedBall c (dist c x) ⊆ _
    rw [hr, closedBall_zero, hcx]
    exact singleton_subset_iff.mpr (subset_closure
      (swept_mono S π e start hkn (path_mem_swept S π e start (k + 1))))
  · change closedBall c (dist c x) ⊆ _
    rw [← closure_ball c hr]
    exact closure_mono hball

theorem record_eq_of_open_disjoint_history {S S' F : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (π : Policy d D E) (e : E) (start : Space d) (n : ℕ)
    (hF : IsOpen F) (hagree : S \ F = S' \ F)
    (hdisj : Disjoint F (swept S π e start n)) :
    record S π e start n = record S' π e start n := by
  apply record_eq_of_agree_outside hlocal hinfinite π e start hagree n
  intro k hk
  exact (hdisj.closure_right hF).mono_right
    (closed_searchBall_subset_closure_swept S π e start hk)

def observedRecord (π : Policy d D E) (e : E) (start : Space d) (n : ℕ)
    (q : Configuration d) : Record d := observed n (record q.1 π e start n)

theorem measurable_prefix (π : Policy d D E) (hD : MeasurableSet D)
    (e : E) (start : Space d) (n : ℕ) : Measurable (observedRecord π e start n) :=
  (measurable_observed n).comp
    ((measurable_record π hD start n).comp (measurable_id.prodMk measurable_const))

def untouchedEvent (F : Set (Space d)) (π : Policy d D E)
    (e : E) (start : Space d) (n : ℕ) (P : Set (Record d)) : Set (Configuration d) :=
  {q | Disjoint F (swept q.1 π e start n) ∧ observedRecord π e start n q ∈ P}

theorem measurableSet_untouchedEvent {F : Set (Space d)} (hF : MeasurableSet F)
    (π : Policy d D E) (hD : MeasurableSet D) (e : E) (start : Space d) (n : ℕ)
    {P : Set (Record d)} (hP : MeasurableSet P) :
    MeasurableSet (untouchedEvent F π e start n P) :=
  ((measurableSet_disjoint_history hF n).preimage
    ((measurable_record π hD start n).comp (measurable_id.prodMk measurable_const))).inter
      (hP.preimage (measurable_prefix π hD e start n))

theorem untouchedEvent_erase_iff (F : PoissonWindow d) (hF : IsOpen F.1)
    (π : Policy d D E) (e : E) (start : Space d) (n : ℕ) (P : Set (Record d))
    (q : Configuration d) (hinfinite : q.1.Infinite) :
    q ∈ untouchedEvent F.1 π e start n P ↔
      restrictConfiguration F.1ᶜ q ∈ untouchedEvent F.1 π e start n P := by
  let q' := restrictConfiguration F.1ᶜ q
  have hi' : q'.1.Infinite := infinite_sdiff_of_locallyFinite q.2 hinfinite F.2.2
  have ha : q.1 \ F.1 = q'.1 \ F.1 := by
    ext z
    simp [q', restrictConfiguration]
  have htransfer {a b : Configuration d}
      (heq : record a.1 π e start n = record b.1 π e start n) :
      a ∈ untouchedEvent F.1 π e start n P ↔
        b ∈ untouchedEvent F.1 π e start n P := by
    simp only [untouchedEvent, mem_ofPred_eq, swept, observedRecord, heq]
  constructor
  · intro hq
    exact (htransfer (record_eq_of_open_disjoint_history q.2 hinfinite
      π e start n hF ha hq.1)).mp hq
  · intro hq'
    exact (htransfer (record_eq_of_open_disjoint_history q'.2 hi'
      π e start n hF ha.symm hq'.1)).mp hq'

end Demon

/-- Full point-process factorization in an untouched window, for every fixed
external seed and every measurable event of the complete demon record. -/
theorem UnitPoissonCountLaw.demon_inside_inter_untouched_prefix
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hd : 0 < d)
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (e : E) (F : PoissonWindow d) (hF : IsOpen F.1) (start : Space d) (n : ℕ)
    (C : Set (Configuration d)) (hC : MeasurableSet C)
    {P : Set (Demon.Record d)} (hP : MeasurableSet P) :
    μ ({ω | restrictConfiguration F.1 (config ω) ∈ C} ∩
      {ω | config ω ∈ Demon.untouchedEvent F.1 π e start n P}) =
    μ {ω | restrictConfiguration F.1 (config ω) ∈ C} *
      μ {ω | config ω ∈ Demon.untouchedEvent F.1 π e start n P} :=
  hProcess.inside_inter_of_erase_iff hd F C (Demon.untouchedEvent F.1 π e start n P) hC
    (Demon.measurableSet_untouchedEvent F.2.1 π hD e start n hP)
    (Demon.untouchedEvent_erase_iff F hF π e start n P)

end Capacity
