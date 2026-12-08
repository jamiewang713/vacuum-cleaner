import Capacity.DemonSampledPast

/-! A common stream of search configurations gives translated reference
cleaners exactly the same increments, even with distance ties. All swept
balls, including searches outside the domain, are translated together. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical

namespace Capacity.Demon

private theorem translate_ball {d : ℕ} (a x : Space d) (r : ℝ) :
    (fun y => a + y) '' ball x r = ball (a + x) r := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_ball, dist_add_left] using hy
  · intro hz
    refine ⟨z - a, ?_, by abel_nf⟩
    have heq : z = a + (z - a) := by abel_nf
    rw [heq] at hz
    simpa only [mem_ball, dist_add_left] using hz

theorem commonStep_translate_of_history
    {d : ℕ} {D D' : Set (Space d)} {E E' : Type*}
    [MeasurableSpace E] [MeasurableSpace E']
    (π : Policy d D E) (π' : Policy d D' E') (n m : ℕ)
    (o : E × Record d) (o' : E' × Record d) (q : Configuration d) (a : Space d)
    (hh : history o.2 n = (fun y => a + y) '' history o'.2 m)
    (hx : o.2.2 n = a + o'.2.2 m)
    (hc : center π n o.1 o.2 = a + center π' m o'.1 o'.2) :
    (commonStep π n (o, q)).2.2 (n + 1) =
        a + (commonStep π' m (o', q)).2.2 (m + 1) ∧
    history (commonStep π n (o, q)).2 (n + 1) =
        (fun y => a + y) '' history (commonStep π' m (o', q)).2 (m + 1) := by
  let q' := translateConfiguration (o'.2.2 m) q
  have hq : (translateConfiguration (o.2.2 n) q).1 = (fun y => a + y) '' q'.1 := by
    change (fun y => o.2.2 n + y) '' q.1 =
      (fun y => a + y) '' ((fun y => o'.2.2 m + y) '' q.1)
    rw [hx, image_image]
    simp only [add_assoc]
  have hs : (translateConfiguration (o.2.2 n) q).1 \ closure (history o.2 n) =
      (fun y => a + y) '' (q'.1 \ closure (history o'.2 m)) := by
    have hcl : (fun y => a + y) '' closure (history o'.2 m) =
        closure ((fun y => a + y) '' history o'.2 m) :=
      (Homeomorph.addLeft a).image_closure _
    rw [hq, hh, ← hcl]
    exact (image_sdiff (fun _ _ h => add_left_cancel h) _ _).symm
  have hn : (commonStep π n (o, q)).2.2 (n + 1) =
      a + (commonStep π' m (o', q)).2.2 (m + 1) := by
    simp only [commonStep, resampledStep_endpoint, next_exterior]
    rw [hs, hc]
    simpa only [Finset.image_empty] using
      nearestUnvisited_translate (q'.2.mono sdiff_subset) a (center π' m o'.1 o'.2) ∅
  refine ⟨hn, ?_⟩
  have hh₁ := resampledStep_history π n o (translateConfiguration (o.2.2 n) q)
  have hh₂ := resampledStep_history π' m o' (translateConfiguration (o'.2.2 m) q)
  change history (commonStep π n (o, q)).2 (n + 1) = _ at hh₁
  change history (commonStep π' m (o', q)).2 (m + 1) = _ at hh₂
  unfold commonStep at hn
  rw [hh₁, hh₂, hh, hc, hn]
  simp only [image_union, image_singleton, translate_ball, dist_add_left]

theorem commonStepRun_reference_translate
    {d : ℕ} (D D' : Set (Space d)) (a start : Space d)
    (Q : ℕ → Configuration d) (k : ℕ) :
    (commonStepRun (stay D Unit) 0 (initialObservation () (a + start)) Q k).2.2 k =
        a + (commonStepRun (stay D' Unit) 0 (initialObservation () start) Q k).2.2 k ∧
    history (commonStepRun (stay D Unit) 0 (initialObservation () (a + start)) Q k).2 k =
        (fun y => a + y) ''
          history (commonStepRun (stay D' Unit) 0 (initialObservation () start) Q k).2 k := by
  induction k with
  | zero => simp [commonStepRun, initialObservation, history]
  | succ k ih =>
      have h := commonStep_translate_of_history (stay D Unit) (stay D' Unit) k k
        (commonStepRun (stay D Unit) 0 (initialObservation () (a + start)) Q k)
        (commonStepRun (stay D' Unit) 0 (initialObservation () start) Q k) (Q k) a
        ih.2 ih.1 (by simpa only [center_stay] using ih.1)
      simpa only [commonStepRun, Nat.zero_add] using h

theorem referenceSample_eq_add_origin
    {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D D' : Set (Space d)) (start : Space d) (ω : ℕ → Ω) (k : ℕ) :
    referenceSample config D (start, ω) k =
      start + referenceSample config D' (0, ω) k := by
  have h := (commonStepRun_reference_translate D D' start 0 (fun j => config (ω j)) k).1
  simpa only [referenceSample, samplePath, Nat.zero_add, add_zero] using h

theorem referenceIncrementSample_eq
    {d : ℕ} {Ω : Type*} (config : Ω → Configuration d)
    (D D' : Set (Space d)) (start start' : Space d) (ω : ℕ → Ω) :
    referenceIncrementSample config D (start, ω) =
      referenceIncrementSample config D' (start', ω) := by
  funext k
  unfold referenceIncrementSample
  rw [referenceSample_eq_add_origin config D D' start ω k,
    referenceSample_eq_add_origin config D' D' start' ω k]
  abel

end Capacity.Demon
