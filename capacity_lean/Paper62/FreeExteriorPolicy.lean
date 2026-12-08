import Paper62.EscapeTrialRecords
import Capacity.ExplorationBoundary

/-! The ordinary walk as a controller in a protected region. Its external
seed holds the exterior configuration. After an exterior outcome the controller
recovers the winning point from the observations preceding that query. -/
noncomputable section
open MeasureTheory Set Metric
open scoped Classical NNReal
namespace Capacity.Paper62
variable {d n : ℕ} {D : Set (Space d)}

def exteriorCandidate (D : Set (Space d)) (fallback : Space d) (q : Configuration d)
    (h : QueryHistory d n) (c : Space d) : Space d :=
  let x := nearestUnvisited (restrictConfiguration (unseenRegion Dᶜ h) q).1 c ∅
  if x ∈ D then fallback else x

theorem exteriorCandidate_outside {fallback : Space d} (hf : fallback ∉ D) (q : Configuration d)
    (h : QueryHistory d n) (c : Space d) : exteriorCandidate D fallback q h c ∉ D := by
  dsimp only [exteriorCandidate]; split_ifs <;> assumption

theorem measurable_exteriorCandidate {Ω : Type*} [MeasurableSpace Ω] (mD : MeasurableSet D)
    (fallback : Space d) {q : Ω → Configuration d} {h : Ω → QueryHistory d n} {c : Ω → Space d}
    (mq : Measurable q) (mh : Measurable h) (mc : Measurable c) :
    Measurable fun z => exteriorCandidate D fallback (q z) (h z) (c z) := by
  have restricted : Measurable (fun z => restrictConfiguration (unseenRegion Dᶜ (h z)) (q z)) := measurable_moving_restrictConfiguration mq
    ((measurableSet_unseenRegion (n:=n) mD.compl).preimage ((mh.comp measurable_fst).prodMk measurable_snd))
  have x := measurable_nearestUnvisited restricted mc (visited := fun _ => ∅) (by simp)
  exact Measurable.ite (mD.preimage x) measurable_const x

def freeQueryCenter (D : Set (Space d)) (start fallback : Space d) (q : Configuration d) :
    (n : ℕ) → QueryHistory d n → Space d
  | 0, _ => start
  | n+1, h =>
    let recd := h (Fin.last n)
    recd.outcome.elim id (fun _ => exteriorCandidate D fallback q (fun i => h i.castSucc) recd.center)

theorem measurable_freeQueryCenter (mD : MeasurableSet D) (start fallback : Space d) (n : ℕ) :
    Measurable fun p : Configuration d × QueryHistory d n => freeQueryCenter D start fallback p.1 n p.2 := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    let recd (p : Configuration d × QueryHistory d (n+1)) := p.2 (Fin.last n)
    have mr : Measurable recd := (measurable_pi_apply _).comp measurable_snd
    let x (p : Configuration d × QueryHistory d (n+1)) := exteriorCandidate D fallback p.1 (fun (i : Fin n) => p.2 i.castSucc) (recd p).center
    have mx : Measurable x := measurable_exteriorCandidate mD fallback measurable_fst
      (measurable_pi_lambda _ fun i => (measurable_pi_apply i.castSucc).comp measurable_snd) (ProtectedQuery.measurable_center.comp mr)
    let choose (p : Space d × QueryOutcome d) := p.2.elim id (fun _ => p.1)
    have mchoose : Measurable choose := by
      apply (MeasurableEquiv.prodSumDistrib (Space d) (Space d) Unit).symm.measurable_comp_iff.mp
      exact measurable_fun_sum measurable_snd measurable_fst
    exact mchoose.comp (mx.prodMk (ProtectedQuery.measurable_outcome.comp mr))

def freeExteriorPolicy (mD : MeasurableSet D) (start fallback : Space d) (hf : fallback ∉ D) :
    ProtectedPolicy d D (Configuration d) where
  action n p :=
    let c := freeQueryCenter D start fallback p.1 n p.2
    (c,nndist c (exteriorCandidate D fallback p.1 p.2 c))
  measurable_action n := by
    have mc := measurable_freeQueryCenter mD start fallback n
    exact mc.prodMk (mc.nndist (measurable_exteriorCandidate mD fallback measurable_fst measurable_snd mc))
  exterior_cutoff n p _ := ⟨_,exteriorCandidate_outside hf p.1 p.2 _,rfl⟩
  next_center n p := by
    dsimp only [freeQueryCenter]
    cases h : (p.2 (Fin.last n)).discovery with
    | none => simpa only [ProtectedQuery.NextCenter,ProtectedQuery.outcome,h,Option.elim_none,Sum.elim_inr] using
        exteriorCandidate_outside hf p.1 (fun (i : Fin n) => p.2 i.castSucc) (p.2 (Fin.last n)).center
    | some w => simp [ProtectedQuery.NextCenter,ProtectedQuery.outcome,h]

end Capacity.Paper62
