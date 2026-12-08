import Paper62.SlabPasting

/-! Reattach a deterministic innovation prefix to a fresh suffix test. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Capacity.Paper62

/-- A fresh-suffix coupling extends over the full original innovation stream.
The suffix innovations and the entire test trajectory retain their joint law.
The Brownian test trajectory is independent of every proposal before the cut. -/
theorem independent_suffix_coupling {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : Measure ((ℕ → Ω) × BrownianTrajectory d)} [IsProbabilityMeasure M]
    (stream : HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M)
    (br : StandardBrownianMotion (fun t z => z.2 t) M) (s : ℕ) :
    let S := (ℕ → Ω) × BrownianTrajectory d
    let after (z : S) := (fun j : ℕ => z.1 (s+j),z.2)
    ∃ M' : Measure S, IsProbabilityMeasure M' ∧
      HasLaw Prod.fst (Measure.infinitePi (fun _ : ℕ => μ)) M' ∧
      StandardBrownianMotion (fun t z => z.2 t) M' ∧
      HasLaw after (M.map after) M' ∧
      IndepFun (fun z : S => fun j : Fin s => z.1 j.val) Prod.snd M' := by
  intro S after
  let pick (j : ℕ) : Fin 2 := if j < s then 0 else 1
  let A := Measure.pi (fun _ : Fin 2 => M)
  let X := selectedSlabStream (d:=d) (Ω:=Ω) pick
  let F (z : Fin 2 → S) := (z 1).2
  let π (z : Fin 2 → S) := (X z,F z)
  have hX : MeasurePreserving X A _ := selected_slab_stream_law μ (fun _ : Fin 2 => M) (fun _ => stream) pick
  have mF : Measurable F := measurable_snd.comp (measurable_pi_apply 1)
  have mπ : Measurable π := hX.measurable.prodMk mF
  have ev (i : Fin 2) : MeasurePreserving (fun z : Fin 2 → S => z i) A M := measurePreserving_eval (fun _ : Fin 2 => M) i
  have hF : StandardBrownianMotion (fun t z => F z t) A := br.pullback (ev 1).measurable (ev 1).hasLaw
  let M' := A.map π
  let : IsProbabilityMeasure M' := Measure.isProbabilityMeasure_map mπ.aemeasurable
  have bm : HasLaw (Prod.snd : S → _) (A.map F) M' := ⟨measurable_snd.aemeasurable,Measure.map_map measurable_snd mπ⟩
  have ma : Measurable after := (measurable_pi_lambda _ (fun j => (measurable_pi_apply (s+j)).comp measurable_fst)).prodMk measurable_snd
  have after_eq : after ∘ π = after ∘ (fun z : Fin 2 → S => z 1) := by
    funext z
    apply Prod.ext
    · funext j
      simp [π,after,X,selectedSlabStream,pick]
    · rfl
  refine ⟨M',inferInstance,⟨measurable_fst.aemeasurable,(Measure.map_map measurable_fst mπ).trans hX.map_eq⟩,
    (standardBrownian_trajectory_law hF (fun z => (F z).continuous)).pullback measurable_snd bm,⟨ma.aemeasurable,?_⟩,?_⟩
  · change (A.map π).map after = _
    rw [Measure.map_map ma mπ,after_eq,← Measure.map_map ma (ev 1).measurable,(ev 1).map_eq]
  let before (z : S) (j : Fin s) := z.1 j.val
  have mb : Measurable before := measurable_pi_lambda _ fun j => (measurable_pi_apply j.val).comp measurable_fst
  have before_eq : before ∘ π = before ∘ (fun z : Fin 2 → S => z 0) := by
    funext z j
    simp [before,π,X,selectedSlabStream,pick,j.isLt]
  have ind : iIndepFun (fun i (z : Fin 2 → S) => z i) A :=
    iIndepFun_pi (μ:=fun _ : Fin 2 => M) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := (ind.indepFun (show (0:Fin 2) ≠ 1 by decide)).comp mb measurable_snd
  change IndepFun before Prod.snd M'
  rw [indepFun_iff_map_prod_eq_prod_map_map mb.aemeasurable measurable_snd.aemeasurable]
  change (A.map π).map (fun w => (before w,w.2)) = ((A.map π).map before).prod ((A.map π).map Prod.snd)
  rw [Measure.map_map (mb.prodMk measurable_snd) mπ,Measure.map_map mb mπ,Measure.map_map measurable_snd mπ,before_eq]
  have eq : (fun w : S => (before w,w.2)) ∘ π = fun w => (before (w 0),F w) := by
    funext w; exact Prod.ext (congrFun before_eq w) rfl
  rw [eq]
  exact h.map_prod_eq_prod_map_map (mb.comp (ev 0).measurable).aemeasurable mF.aemeasurable

end Capacity.Paper62
