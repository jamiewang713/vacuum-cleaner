import Capacity.DemonClosedRestart
import Capacity.DemonHistory

/-! Adaptive search centers have no radial ties among the unexamined dust.
The conditional exterior law proves this without restricting the demon's
center to a fixed point or a dust point. Closing the history therefore removes
no additional uncollected point, simultaneously at all finite times. -/

noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal Classical

namespace Capacity

theorem measurableSet_radialInjective {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {config : Ω → Configuration d} (hc : Measurable config)
    {u : Ω → Space d} (hu : Measurable u) :
    MeasurableSet {ω | Set.InjOn (dist (u ω)) (config ω).1} := by
  change MeasurableSet {ω | ∀ x ∈ (config ω).1, ∀ y ∈ (config ω).1,
    dist (u ω) x = dist (u ω) y → x = y}
  apply measurableSet_forall_configuration hc
  apply measurableSet_forall_configuration (hc.comp measurable_fst)
  have heq := measurableSet_eq_fun
    ((hu.comp (measurable_fst.comp measurable_fst)).dist
      (measurable_snd.comp measurable_fst))
    ((hu.comp (measurable_fst.comp measurable_fst)).dist measurable_snd)
  have hxy := measurableSet_eq_fun (measurable_snd.comp measurable_fst)
    (measurable_snd : Measurable (fun p : (Ω × Space d) × Space d => p.2))
  convert heq.compl.union hxy using 1
  ext p
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or, Function.comp_apply]

set_option maxHeartbeats 800000 in
theorem UnitPoissonCountLaw.demon_exterior_radial_injective_ae
    {d : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {config : Ω → Configuration d}
    (hProcess : UnitPoissonCountLaw μ config) (hc : Measurable config) (hd : 0 < d)
    (ν : Measure E) [IsProbabilityMeasure ν]
    {D : Set (Space d)} (π : Demon.Policy d D E) (hD : MeasurableSet D)
    (start : Space d) (n : ℕ) :
    ∀ᵐ p : E × Ω ∂ν.prod μ,
      Set.InjOn (dist (Demon.center π n p.1 (Demon.record (config p.2).1 π p.1 start n)))
        ((config p.2).1 \ closure (Demon.swept (config p.2).1 π p.1 start n)) := by
  have : IsProbabilityMeasure μ := hProcess.isProbabilityMeasure
  let M := ν.prod μ
  let o := Demon.observation config π start n
  have ho : Measurable o := Demon.measurable_observation hc π hD start n
  let X := fun p : E × Ω =>
    (o p, Demon.exteriorConfiguration n (o p).2 (config p.2))
  let Y := fun p : (E × Ω) × Ω =>
    (o p.1, Demon.exteriorConfiguration n (o p.1).2 (config p.2))
  have hX : Measurable X := ho.prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp ho).prodMk (hc.comp measurable_snd)))
  have hY : Measurable Y := (ho.comp measurable_fst).prodMk
    ((Demon.measurable_exteriorConfiguration n).comp
      ((measurable_snd.comp (ho.comp measurable_fst)).prodMk (hc.comp measurable_snd)))
  let P := fun q : (E × Demon.Record d) × Configuration d =>
    Set.InjOn (dist (Demon.center π n q.1.1 q.1.2)) q.2.1
  have hP : MeasurableSet {q | P q} :=
    measurableSet_radialInjective measurable_snd
      ((Demon.measurable_center π hD n).comp measurable_fst)
  have hae : ∀ᵐ p : (E × Ω) × Ω ∂M.prod μ, P (Y p) := by
    apply (Measure.ae_prod_iff_ae_ae (hP.preimage hY)).mpr
    apply Filter.Eventually.of_forall
    intro p
    filter_upwards [hProcess.radial_injective_ae hd (Demon.center π n (o p).1 (o p).2)]
      with ω hω
    exact (hω _ (mem_insert _ _)).mono inter_subset_left
  have hlaw : M.map X = (M.prod μ).map Y :=
    hProcess.demon_open_exterior_joint_law hc hd ν π hD start n
  have ha : ∀ᵐ p ∂M, P (X p) := by
    apply (ae_map_iff hX.aemeasurable hP).mp
    rw [hlaw]
    exact (ae_map_iff hY.aemeasurable hP).mpr hae
  simpa only [P, X, o, Demon.observation, Demon.observedRecord,
    Demon.exteriorConfiguration, Demon.center_observed, Demon.history_observed,
    restrictConfiguration, Demon.swept, sdiff_eq] using ha

namespace Demon
variable {d : ℕ} {D : Set (Space d)} {E : Type*} [MeasurableSpace E]

theorem fresh_closed_configuration_eq_of_radial_injective {S : Set (Space d)}
    (hlocal : LocallyFiniteConfiguration S) (hinfinite : S.Infinite)
    (π : Policy d D E) (e : E) (start : Space d)
    (hties : ∀ n, Set.InjOn (dist (center π n e (record S π e start n)))
      (S \ closure (swept S π e start n))) (n : ℕ) :
    S \ closure (swept S π e start n) = S \ swept S π e start n := by
  induction n with
  | zero => simp [swept, history, record, isClosed_singleton.closure_eq]
  | succ n ih =>
      apply Subset.antisymm
      · exact sdiff_subset_sdiff_right subset_closure
      · intro y hy
        refine ⟨hy.1, ?_⟩
        intro hclosed
        have hyold : y ∈ S \ swept S π e start n :=
          ⟨hy.1, fun h => hy.2 (swept_mono S π e start (by omega) h)⟩
        have hyext : y ∈ S \ closure (swept S π e start n) := ih.symm ▸ hyold
        have hx := path_succ_fresh hlocal hinfinite π e start n
        have hxext : path S π e start (n + 1) ∈ S \ closure (swept S π e start n) :=
          ih.symm ▸ hx
        have hmin := (next_spec hlocal hinfinite π n e (record S π e start n)).2 y hyold
        rw [swept_succ, closure_union, closure_union, closure_union,
          isClosed_singleton.closure_eq, isClosed_singleton.closure_eq] at hclosed
        have hle : dist (center π n e (record S π e start n)) y ≤
            dist (center π n e (record S π e start n)) (path S π e start (n + 1)) := by
          rcases hclosed with h | h | h | h
          · exact False.elim (hyext.2 h)
          · have heq : y = path S π e start (n + 1) := h
            rw [heq]
          · have heq : y = center π n e (record S π e start n) := h
            rw [heq, dist_self]
            exact dist_nonneg
          · have hb := closure_minimal (ball_subset_closedBall :
                ball (center π n e (record S π e start n))
                  (dist (center π n e (record S π e start n)) (path S π e start (n + 1))) ⊆
                closedBall _ _) isClosed_closedBall h
            simpa only [mem_closedBall, dist_comm] using hb
        have heq : y = path S π e start (n + 1) :=
          hties n hyext hxext (le_antisymm hle (by simpa only [path_succ] using hmin))
        exact hy.2 (heq ▸ path_mem_swept S π e start (n + 1))

end Demon
end Capacity
