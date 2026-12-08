import Paper62.CutoffAgreement
import Paper62.IsotropicSections

/-! Rotational symmetry of the cutoff process, including its auxiliary
direction and the queries where the active history is cleared. -/

noncomputable section
open MeasureTheory Metric Set ProbabilityTheory
open scoped Classical ENNReal Pointwise

namespace Capacity.Paper62

def rotateDirection {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d) (θ : sphere (0 : Space d) 1) :
    sphere (0 : Space d) 1 := ⟨T θ.1, by simp⟩

private theorem measurable_rotateDirection {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d) :
    Measurable (rotateDirection T) := by
  unfold rotateDirection
  fun_prop

theorem uniformDirection_rotation {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d) :
    (uniformDirection d).map (rotateDirection T) = uniformDirection d := by
  rw [uniformDirection, Measure.map_smul]
  congr 1
  ext1 B hB
  rw [Measure.map_apply (measurable_rotateDirection T) hB, Measure.toSphere_apply' _
    (hB.preimage (measurable_rotateDirection T)), Measure.toSphere_apply' _ hB]
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' (rotateDirection T ⁻¹' B)) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' B)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨θ,hθ,rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨rotateDirection T θ,hθ,rfl⟩, (T.map_smul r θ.1).symm⟩
    · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨rotateDirection T.symm θ, ?_,rfl⟩, T.injective ?_⟩
      · simpa [rotateDirection] using hθ
      · simpa [rotateDirection] using he
  rw [hcone]
  congr 1
  exact (T.toHomeomorph.measurableEmbedding.map_apply volume _).symm.trans
    (congrArg (fun m : Measure (Space d) => m _) T.measurePreserving.map_eq)

private theorem cutoffStep_rotate {d : ℕ} (T : Space d ≃ₗᵢ[ℝ] Space d) (a : ℝ)
    (s : Space d × Set (Space d)) (q : Configuration d) (θ : sphere (0 : Space d) 1)
    (hinj : Set.InjOn (dist (0 : Space d)) q.1) :
    cutoffStep a (T s.1,T '' s.2) (isometryConfiguration T q) (rotateDirection T θ) =
      (T (cutoffStep a s q θ).1,T '' (cutoffStep a s q θ).2) := by
  let K := cutoffCandidates a s.1 s.2 q
  let L := cutoffCandidates a (T s.1) (T '' s.2) (isometryConfiguration T q)
  have he : L.1 = T '' K.1 := by
    ext y
    obtain ⟨w,rfl⟩ := T.surjective y
    have hmem (S : Set (Space d)) (z : Space d) : T z ∈ T '' S ↔ z ∈ S := by
      constructor
      · rintro ⟨z',hz',heq⟩
        exact T.injective heq ▸ hz'
      · exact mem_image_of_mem T
    change (T w ∈ T '' q.1 ∧ ‖T w‖ ≤ 1.05*a ∧ T s.1 + T w ∉ T '' s.2) ↔ T w ∈ T '' K.1
    rw [← T.map_add, hmem, hmem, hmem, T.norm_map]
    rfl
  by_cases hK : K.1.Nonempty
  · let z := nearestUnvisited K.1 0 ∅
    have hz := nearestUnvisited_isGreedyChoice K.2 0 ∅ (by simpa using hK)
    have hzK : z ∈ K.1 := hz.1.1
    have hzL : T z ∈ L.1 := he ▸ mem_image_of_mem T hzK
    have hL : L.1.Nonempty := ⟨_,hzL⟩
    have hclosest : nearestUnvisited L.1 0 ∅ = T z := by
      apply nearestUnvisited_eq_of_isGreedyChoice L.2
      refine ⟨⟨hzL,by simp⟩, ?_⟩
      intro y hy
      obtain ⟨w,hw,rfl⟩ := he ▸ hy.1
      have hzw := (hz.2 w ⟨hw,by simp⟩).1
      have hd (u : Space d) : dist 0 (T u) = dist 0 u := by simp
      rw [hd,hd]
      exact ⟨hzw,fun h => le_of_eq (congrArg (fun v => lexPoint (T v)) (hinj hzK.1 hw.1 h))⟩
    have hball : T '' ball s.1 ‖z‖ = ball (T s.1) ‖T z‖ := by
      rw [T.norm_map]
      exact T.toIsometryEquiv.image_ball _ _
    simp only [cutoffStep, ← show L = cutoffCandidates a (T s.1) (T '' s.2) (isometryConfiguration T q) from rfl,
      ← show K = cutoffCandidates a s.1 s.2 q from rfl, if_pos hK, if_pos hL, hclosest, map_add,
      image_union, ← show z = nearestUnvisited K.1 0 ∅ from rfl, hball]
  · have hL : ¬L.1.Nonempty := by simpa [he] using hK
    simp only [cutoffStep, ← show L = cutoffCandidates a (T s.1) (T '' s.2) (isometryConfiguration T q) from rfl,
      ← show K = cutoffCandidates a s.1 s.2 q from rfl, if_neg hK, if_neg hL, map_add,
      map_smul, rotateDirection, image_empty]

/-- The endpoint of a fresh cutoff walk started at the origin has an
orthogonally invariant law at every lag. Radial ties are removed using the
Poisson count law for the original proposal before restricting to candidates. -/
theorem cutoff_endpoint_isotropic {d : ℕ} (hd : 0 < d) (a : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {config : Ω → Configuration d}
    (hp : UnitPoissonCountLaw μ config) (hc : Measurable config) (j : ℕ) :
    OrthogonallyInvariant ((cutoffInnovationLaw hd μ).map
      (fun w => (sampledCutoffRun a config (0,∅) w j).1)) := by
  intro T
  let := uniformDirection_probability hd
  let ν := μ.prod (uniformDirection d)
  let π := cutoffInnovationLaw hd μ
  let f (p : Ω × sphere (0 : Space d) 1) := (config p.1, p.2)
  let g (p : Ω × sphere (0 : Space d) 1) := (isometryConfiguration T (config p.1), rotateDirection T p.2)
  have hf : Measurable f := (hc.comp measurable_fst).prodMk measurable_snd
  have hg : Measurable g := ((measurable_isometryConfiguration T).comp
    (hc.comp measurable_fst)).prodMk ((measurable_rotateDirection T).comp measurable_snd)
  have hcfg : μ.map (isometryConfiguration T ∘ config) = μ.map config := by
    ext1 E hE
    rw [Measure.map_apply ((measurable_isometryConfiguration T).comp hc) hE, Measure.map_apply hc hE]
    exact (hp.linearIsometry T).configuration_event_probability_eq hp hE
  have he : ν.map g = ν.map f := by
    change (μ.prod _).map (Prod.map (isometryConfiguration T ∘ config) (rotateDirection T)) =
      (μ.prod _).map (Prod.map config id)
    rw [← Measure.map_prod_map _ _ ((measurable_isometryConfiguration T).comp hc) (measurable_rotateDirection T),
      ← Measure.map_prod_map _ _ hc measurable_id, hcfg, uniformDirection_rotation, Measure.map_id]
  let F (w : ℕ → Ω × sphere (0 : Space d) 1) (i : ℕ) := f (w i)
  let G (w : ℕ → Ω × sphere (0 : Space d) 1) (i : ℕ) := g (w i)
  have hF : Measurable F := measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i))
  have hG : Measurable G := measurable_pi_lambda _ (fun i => hg.comp (measurable_pi_apply i))
  have hstream : π.map G = π.map F := by
    change (Measure.infinitePi (fun _ : ℕ => ν)).map (fun w i => g (w i)) =
      (Measure.infinitePi (fun _ : ℕ => ν)).map (fun w i => f (w i))
    rw [Measure.infinitePi_map_pi _ (fun _ => hg), Measure.infinitePi_map_pi _ (fun _ => hf)]
    simp only [he]
  let Y (w : ℕ → Configuration d × sphere (0 : Space d) 1) :=
    cutoffRun a (0,∅) (fun i => (w i).1) (fun i => (w i).2)
  let Z (w : ℕ → Configuration d × sphere (0 : Space d) 1) := (Y w j).1
  have hZ : Measurable Z := (cutoffRun_measurable a 0 MeasurableSet.empty
    (fun i => measurable_fst.comp (measurable_pi_apply i)) (fun i => measurable_snd.comp (measurable_pi_apply i)) j).1
  have hnoties : ∀ᵐ w ∂π, ∀ i, Set.InjOn (dist (0 : Space d)) (config (w i).1).1 := by
    apply ae_all_iff.mpr
    intro i
    have hbase : ∀ᵐ ω ∂μ, Set.InjOn (dist (0 : Space d)) (config ω).1 :=
      (hp.radial_injective_ae hd 0).mono (fun ω h => h 0 (mem_insert _ _))
    have hpair : ∀ᵐ p ∂ν, Set.InjOn (dist (0 : Space d)) (config p.1).1 :=
      Measure.quasiMeasurePreserving_fst.ae hbase
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.ae hpair
  have horbit : (fun w => Z (G w)) =ᵐ[π] (fun w => T (Z (F w))) := by
    filter_upwards [hnoties] with w hw
    have hstate (i : ℕ) : Y (G w) i = (T (Y (F w) i).1, T '' (Y (F w) i).2) := by
      induction i with
      | zero => simp [Y,cutoffRun]
      | succ i ih =>
        change cutoffStep a (Y (G w) i) _ _ = _
        rw [ih]
        exact cutoffStep_rotate T a (Y (F w) i) _ _ (hw i)
    exact congrArg Prod.fst (hstate j)
  change (π.map (Z ∘ F)).map T = π.map (Z ∘ F)
  rw [Measure.map_map T.continuous.measurable (hZ.comp hF)]
  calc
    _ = π.map (Z ∘ G) := Measure.map_congr horbit.symm
    _ = (π.map G).map Z := (Measure.map_map hZ hG).symm
    _ = _ := by rw [hstream, Measure.map_map hZ hF]

end Capacity.Paper62
