import Paper62.ProtectedSearch

/-! A finite protected play on one fixed point configuration. The controller
receives only an independent seed and the completed records. It selects
the center and cutoff before the next radial search starts. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical NNReal

namespace Capacity.Paper62

namespace ProtectedQuery
variable {d : ℕ}

def outcome (q : ProtectedQuery d) : QueryOutcome d :=
  q.discovery.elim (.inr ()) Sum.inl

private def encode (q : ProtectedQuery d) := (q.center,q.radius,q.outcome)

instance : MeasurableSpace (ProtectedQuery d) := MeasurableSpace.comap encode inferInstance

theorem measurable_center : Measurable (ProtectedQuery.center (d := d)) :=
  measurable_fst.comp (comap_measurable encode)
theorem measurable_radius : Measurable (ProtectedQuery.radius (d := d)) :=
  measurable_snd.fst.comp (comap_measurable encode)
theorem measurable_outcome : Measurable (outcome (d := d)) :=
  measurable_snd.snd.comp (comap_measurable encode)

theorem measurable_project {V : Set (Space d)} (hV : MeasurableSet V) :
    Measurable (fun q : ProtectedQuery d => q.project V) := by
  classical
  let mask : QueryOutcome d → QueryOutcome d := Sum.elim
    (fun w => if w ∈ V then .inl w else .inr ()) (fun _ => .inr ())
  have mm : Measurable mask := (Measurable.ite hV measurable_inl measurable_const).sumElim measurable_const
  have he : encode ∘ (fun q : ProtectedQuery d => q.project V) =
      fun q => (q.center,q.radius,mask q.outcome) := by
    funext q
    cases q with
    | mk c r w =>
      cases w with
      | none => rfl
      | some w => by_cases h : w ∈ V <;> simp [encode,project,outcome,mask,h]
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap _ (MeasurableSpace.comap encode _) ≤ _
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  rw [he]
  exact measurable_center.prodMk (measurable_radius.prodMk (mm.comp measurable_outcome))

theorem measurable_record {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Space d}
    {L : Ω → ℝ≥0} {o : Ω → QueryOutcome d} (hc : Measurable c) (hL : Measurable L)
    (ho : Measurable o) : Measurable (fun ω => queryRecord (c ω) (L ω) (o ω)) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap _ (MeasurableSpace.comap encode _) ≤ _
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  let R (p : (Space d × ℝ≥0) × QueryOutcome d) : ℝ≥0 :=
    p.2.elim (fun w => nndist p.1.1 w) (fun _ => p.1.2)
  have hmR : Measurable R := by
    apply (MeasurableEquiv.prodSumDistrib (Space d × ℝ≥0) (Space d) Unit).symm.measurable_comp_iff.mp
    apply measurable_fun_sum
    · exact measurable_fst.fst.nndist measurable_snd
    · exact measurable_fst.snd
  have he : encode ∘ (fun ω => queryRecord (c ω) (L ω) (o ω)) =
      fun ω => (c ω,R ((c ω,L ω),o ω),o ω) := by
    funext ω
    simp only [Function.comp_apply]
    cases h : o ω with
    | inl w => rfl
    | inr u => cases u; rfl
  rw [he]
  exact hc.prodMk ((hmR.comp ((hc.prodMk hL).prodMk ho)).prodMk ho)

end ProtectedQuery

abbrev QueryHistory (d n : ℕ) := Fin n → ProtectedQuery d

def unseenRegion {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) :=
  {z ∈ D | ∀ i, z ∉ closedBall (h i).center (h i).radius}

theorem measurableSet_unseenRegion {d n : ℕ} {D : Set (Space d)} (hD : MeasurableSet D) :
    MeasurableSet {p : QueryHistory d n × Space d | p.2 ∈ unseenRegion D p.1} := by
  apply (hD.preimage measurable_snd).inter
  change MeasurableSet {p : QueryHistory d n × Space d | ∀ i, p.2 ∉ closedBall (p.1 i).center (p.1 i).radius}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have mq : Measurable (fun p : QueryHistory d n × Space d => p.1 i) := (measurable_pi_apply i).comp measurable_fst
  exact (measurableSet_le (measurable_snd.dist (ProtectedQuery.measurable_center.comp mq))
    (ProtectedQuery.measurable_radius.coe_nnreal_real.comp mq)).compl

theorem unseenRegion_snoc {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n) (q : ProtectedQuery d) :
    unseenRegion D (Fin.snoc h q) = unseenRegion D h \ closedBall q.center q.radius := by
  ext z
  change (z ∈ D ∧ ∀ i, _) ↔ (z ∈ D ∧ ∀ i, _) ∧ _
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  tauto

theorem restrict_unseen_snoc {d n : ℕ} (D : Set (Space d)) (h : QueryHistory d n)
    (q : ProtectedQuery d) (p : Configuration d) :
    restrictConfiguration (unseenRegion D (Fin.snoc h q)) (restrictConfiguration (unseenRegion D h) p) =
      restrictConfiguration (unseenRegion D (Fin.snoc h q)) p := by
  rw [unseenRegion_snoc]
  apply Subtype.ext
  ext w
  change (w ∈ p.1 ∧ w ∈ unseenRegion D h) ∧ (w ∈ unseenRegion D h ∧ w ∉ closedBall q.center q.radius) ↔
    w ∈ p.1 ∧ w ∈ unseenRegion D h ∧ w ∉ closedBall q.center q.radius
  tauto

theorem search_restrict_unseen {d : ℕ} (U : Set (Space d)) (c : Space d) (L : ℝ≥0)
    (q : Configuration d) : protectedSearch U c L (restrictConfiguration U q) = protectedSearch U c L q := by
  apply protectedSearch_local U c L q _ _ le_rfl
  intro z hz
  exact ⟨fun h => ⟨h,hz.1⟩,fun h => h.1⟩

structure ProtectedPolicy (d : ℕ) (D : Set (Space d)) (E : Type*) [MeasurableSpace E] where
  action : (n : ℕ) → E × QueryHistory d n → Space d × ℝ≥0
  measurable_action : ∀ n, Measurable (action n)
  exterior_cutoff : ∀ n p, (action n p).1 ∈ D → ∃ w ∉ D, dist (action n p).1 w = (action n p).2
  next_center : ∀ n (p : E × QueryHistory d (n+1)), (p.2 (Fin.last n)).NextCenter D (action (n+1) p).1

namespace ProtectedPolicy
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

def observe (π : ProtectedPolicy d D E) (n : ℕ) (e : E) (h : QueryHistory d n) (q : Configuration d) :=
  let a := π.action n (e,h)
  queryRecord a.1 a.2 (protectedSearch (unseenRegion D h) a.1 a.2 q)

def history (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) : (n : ℕ) → QueryHistory d n
  | 0 => Fin.elim0
  | n+1 => let h := π.history e q n; Fin.snoc h (π.observe n e h q)

theorem measurable_observe (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : (E × QueryHistory d n) × Configuration d => π.observe n p.1.1 p.1.2 p.2) := by
  have ma : Measurable (fun p : (E × QueryHistory d n) × Configuration d => π.action n p.1) :=
    (π.measurable_action n).comp measurable_fst
  apply ProtectedQuery.measurable_record ma.fst ma.snd
  apply measurable_protectedSearch (U := fun p => unseenRegion D p.1.2) measurable_snd _ ma.fst ma.snd
  exact (measurableSet_unseenRegion hD).preimage ((measurable_snd.comp measurable_fst.fst).prodMk measurable_snd)

theorem measurable_snoc_history {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {h : Ω → QueryHistory d n} {q : Ω → ProtectedQuery d} (hh : Measurable h) (hq : Measurable q) :
    Measurable (fun ω => (Fin.snoc (h ω) (q ω) : QueryHistory d (n+1))) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hq
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp hh

theorem measurable_history (π : ProtectedPolicy d D E) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : E × Configuration d => π.history p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let F (p : E × Configuration d) := ((p.1,π.history p.1 p.2 n),p.2)
    have mF : Measurable F := (measurable_fst.prodMk ih).prodMk measurable_snd
    have hq := (π.measurable_observe hD n).comp mF
    simp only [Function.comp_def,F] at hq
    rw [show (fun p : E × Configuration d => π.history p.1 p.2 (n+1)) =
      fun p => (Fin.snoc (π.history p.1 p.2 n) (π.observe n p.1 (π.history p.1 p.2 n) p.2) :
        QueryHistory d (n+1)) from rfl]
    exact measurable_snoc_history ih hq

theorem observe_feasible (π : ProtectedPolicy d D E) (n : ℕ) (e : E) (h : QueryHistory d n)
    (q : Configuration d) : (π.observe n e h q).Feasible D :=
  protectedSearch_feasible (fun _ hz => hz.1) _ _ (π.exterior_cutoff n (e,h)) q

end ProtectedPolicy
end Capacity.Paper62
