import Paper62.FreeEscape

/-! Exact addition of the one-step variances of the history-free walk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem free_endpoint_L2 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {config : Ω → Configuration d} (hp : UnitPoissonCountLaw μ config)
    (hc : Measurable config) (hd : 0 < d) (m : ℕ) :
    let a := unitVolumeRadius d
    let P := cutoffInnovationLaw hd μ
    let Z := freeBlockEndpoint a config 0
    (eLpNorm (Z m) 2 P).toReal = Real.sqrt m * (eLpNorm (Z 1) 2 P).toReal := by
  intro a P Z
  let := uniformDirection_probability hd
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ => μ.prod (uniformDirection d))))
  let U (i : ℕ) (w : ℕ → Ω × sphere (0 : Space d) 1) := freeCutoffIncrement a (config (w i).1) (w i).2
  have hU (i : ℕ) : U i = fun w => (cutoffBlockState a config i w (i+1)).1 := by
    funext w
    simp [U,cutoffBlockState,sampledCutoffRun,cutoffRun,noiseTail,freeCutoffIncrement]
  have hm (i : ℕ) : Measurable (U i) := (hU i) ▸ cutoffBlockState_measurable a hc i (i+1)
  have hsum (n : ℕ) : Z n = ∑ i ∈ Finset.range n, U i := by
    funext w
    simp [Z,freeBlockEndpoint,hU,Finset.sum_apply]
  have hLp (n : ℕ) : MemLp (Z n) 2 P := MemLp.of_bound
    (freeBlockEndpoint_measurable hc a 0 n).aestronglyMeasurable _ (ae_of_all _ (freeBlockEndpoint_le
      (unitVolumeRadius_pos d).le config 0 n))
  have hUs (i : ℕ) := cutoffBlock_tip_centered hd (unitVolumeRadius_pos d).le hp hc i (i+1)
  have hcenter (n : ℕ) : ∫ w, Z n w ∂P = 0 := by
    rw [hsum]
    simp only [Finset.sum_apply,hU]
    rw [integral_finsetSum _ (fun i _ => (hUs i).1)]
    exact Finset.sum_eq_zero fun i _ => (hUs i).2
  have hstep (i : ℕ) : MemLp (U i) 2 P := by
    apply MemLp.of_bound (hm i).aestronglyMeasurable (1.05*a)
    exact ae_of_all _ (fun w => by simpa only [U,freeCutoffIncrement,dist_zero_right] using
      (cutoffStep_invariants (unitVolumeRadius_pos d).le (0,∅) (config (w i).1) (w i).2).1)
  obtain ⟨hind,hlaw⟩ := freeCutoffIncrement_iid hd a μ hc
  have hequal (i : ℕ) : eLpNorm (U i) 2 P = eLpNorm (U 0) 2 P := by
    have he : P.map (U i) = P.map (U 0) := (hlaw i).trans (hlaw 0).symm
    have hm' (k : ℕ) : eLpNorm (U k) 2 P = eLpNorm (id : Space d → Space d) 2 (P.map (U k)) :=
      (eLpNorm_map_measure measurable_id.aestronglyMeasurable (hm k).aemeasurable).symm
    rw [hm' i,hm' 0,he]
  have hvar (n : ℕ) : (eLpNorm (Z n) 2 P).toReal^2 = n*(eLpNorm (U 0) 2 P).toReal^2 := by
    induction n with
    | zero => simp [hsum]
    | succ n ih =>
      have hi : IndepFun (Z n) (U n) P := (hsum n) ▸
        hind.indepFun_finsetSum_of_notMem hm (Finset.notMem_range_self)
      have h := independent_centered_L2_add (hLp n) (hstep n) hi (hcenter n)
      have hadd : Z (n+1) = Z n + U n := by rw [hsum,hsum,Finset.sum_range_succ]
      rw [hadd,h,hequal n,ih,Nat.cast_succ]
      ring
  have h₁ : Z 1 = U 0 := by simp [hsum]
  rw [h₁]
  apply (sq_eq_sq₀ ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),hvar]

end Capacity.Paper62
