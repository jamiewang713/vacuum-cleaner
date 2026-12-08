import Capacity.ThickenedSweepBoundary

/-! Attainment of a first thickened-heavy reveal when test centers and radii
vary. These are deterministic finite-sweep facts, not a definition or an
assumption about the manuscript's unspecified induction stopping rule. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Classical
namespace Capacity

private theorem eventually_mem_moving_ball {d : ℕ} {centers : ℕ → Space d}
    {radii : ℕ → ℝ} {x : Space d} {r : ℝ}
    (hx : Tendsto centers atTop (𝓝 x)) (hr : Tendsto radii atTop (𝓝 r))
    (z : Space d) (hne : dist z x ≠ r) :
    ∀ᶠ n in atTop, (z ∈ ball (centers n) (radii n) ↔ z ∈ ball x r) ∧
      (z ∈ closedBall (centers n) (radii n) ↔ z ∈ closedBall x r) := by
  have ht := ((tendsto_const_nhds (x := z)).dist hx).sub hr
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [ht.eventually (eventually_lt_nhds (show dist z x - r < 0 by linarith))]
      with n hn
    have hnr : dist z (centers n) < radii n := by linarith
    exact ⟨iff_of_true hnr hlt, iff_of_true hnr.le hlt.le⟩
  · filter_upwards [ht.eventually (eventually_gt_nhds (show 0 < dist z x - r by linarith))]
      with n hn
    have hnr : radii n < dist z (centers n) := by linarith
    exact ⟨iff_of_false (not_lt.mpr hnr.le) (not_lt.mpr hgt.le),
      iff_of_false (not_le.mpr hnr) (not_le.mpr hgt)⟩

/-- Joint continuity in the reveal radius, test center and test radius.
Only the two moving spheres can obstruct pointwise convergence of indicators;
both have zero volume. The old thickening is fixed during this argument. -/
theorem continuous_thickened_sweep_volume_joint {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Continuous (fun q : ℝ × (Space d × ℝ) =>
      volume (cthickening b (partialSweepHistory v n q.1) ∩ ball q.2.1 q.2.2)) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simp_rw [cthickening_partialSweepHistory v n hb]
  apply continuous_iff_seqContinuous.mpr
  intro qs q hq
  have hcenters := hq.snd_nhds.fst_nhds
  have hradii := hq.snd_nhds.snd_nhds
  have hstep := (tendsto_const_nhds (x := b)).add
    (hq.fst_nhds.max (tendsto_const_nhds (x := (0 : ℝ))))
  apply tendsto_measure_of_ae_tendsto_indicator atTop
    ((isClosed_cthickening.measurableSet.union measurableSet_closedBall).inter measurableSet_ball)
    (fun _ => (isClosed_cthickening.measurableSet.union measurableSet_closedBall).inter
      measurableSet_ball)
    (B := closedBall q.2.1 (q.2.2 + 2)) measurableSet_closedBall
    (measure_closedBall_lt_top (μ := volume) (x := q.2.1) (r := q.2.2 + 2)).ne
  · have hdist := hcenters.dist (tendsto_const_nhds (x := q.2.1))
    filter_upwards [hdist.eventually (eventually_lt_nhds
      (show dist q.2.1 q.2.1 < 1 by simp)),
      hradii.eventually (eventually_lt_nhds (show q.2.2 < q.2.2 + 1 by linarith))] with j hj hrj
    intro z hz
    have hzj := mem_ball.mp hz.2
    exact mem_closedBall.mpr ((dist_triangle z (qs j).2.1 q.2.1).trans (by linarith))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere volume (v n) (b + max q.1 0)),
      measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume q.2.1 q.2.2)] with z hzs hzq
    have hss := eventually_mem_moving_ball (tendsto_const_nhds (x := v n)) hstep z hzs
    have hqq := eventually_mem_moving_ball hcenters hradii z hzq
    filter_upwards [hss, hqq] with j hjs hjq
    simp only [mem_inter_iff, mem_union]
    rw [hjs.2, hjq.1]

theorem continuous_inductionHeavyThreshold {d : ℕ} (hd : 0 < d) :
    Continuous (inductionHeavyThreshold d) := by
  have hf := continuous_marked_ball_volume_toReal hd (0 : Space d) MeasurableSet.univ
  simp only [inter_univ] at hf
  exact ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp hf)

theorem inductionHeavyThreshold_pos {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    0 < inductionHeavyThreshold d r := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold inductionHeavyThreshold
  apply ENNReal.ofReal_pos.mpr
  apply Real.sqrt_pos.mpr
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : Space d) hr).ne' measure_ball_lt_top.ne

/-- The heavy threshold eventually exceeds any finite volume. -/
theorem exists_large_inductionHeavyThreshold {d : ℕ} (hd : 0 < d)
    {V : ℝ≥0∞} (hV : V ≠ ∞) (a : ℝ) :
    ∃ r : ℝ, a < r ∧ 0 < r ∧ V < inductionHeavyThreshold d r := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let u := (volume (ball (0 : Space d) 1)).toReal
  have hu : 0 < u := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space d) zero_lt_one).ne' measure_ball_lt_top.ne
  let r := max (max 1 a) ((V.toReal + 1) ^ 2 / u) + 1
  have hr1 : 1 ≤ r := by
    have h := (le_max_left (1 : ℝ) a).trans
      (le_max_left (max 1 a) ((V.toReal + 1) ^ 2 / u))
    dsimp [r]
    linarith
  have hra : a < r := ((le_max_right (1 : ℝ) a).trans
    (le_max_left (max 1 a) ((V.toReal + 1) ^ 2 / u))).trans_lt (lt_add_one _)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hlarge : (V.toReal + 1) ^ 2 < r * u := by
    apply (div_lt_iff₀ hu).mp
    exact (le_max_right (max 1 a) _).trans_lt (lt_add_one _)
  have hvball : (volume (ball (0 : Space d) r)).toReal = r ^ d * u := by
    rw [Measure.addHaar_ball_of_pos volume _ hr0]
    simp only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr0.le _)]
    rfl
  have hpow : r ≤ r ^ d := le_self_pow₀ hr1 (Nat.ne_of_gt hd)
  have hquad : V.toReal ^ 2 < (volume (ball (0 : Space d) r)).toReal := by
    rw [hvball]
    nlinarith [ENNReal.toReal_nonneg (a := V), mul_le_mul_of_nonneg_right hpow hu.le]
  have hroot : V.toReal < Real.sqrt ((volume (ball (0 : Space d) r)).toReal) := by
    nlinarith [ENNReal.toReal_nonneg (a := V),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := volume (ball (0 : Space d) r))),
      Real.sqrt_nonneg ((volume (ball (0 : Space d) r)).toReal)]
  refine ⟨r, hra, hr0, ?_⟩
  calc
    V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hV).symm
    _ < inductionHeavyThreshold d r :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hroot

/-- A compact family of test balls has an attained first crossing during a
finite sweep. Continuity of the threshold is a property of the deterministic
test function; the application below proves it for the manuscript threshold. -/
theorem exists_first_compact_thickened_sweep_hit {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (tests : Set (Space d × ℝ)) (hcompact : IsCompact tests)
    (H : ℝ → ℝ≥0∞) (hH : Continuous H)
    (hstart : ∀ q ∈ tests,
      volume (cthickening b (pathHistory v n) ∩ ball q.1 q.2) < H q.2)
    (hend : ∃ q ∈ tests,
      H q.2 ≤ volume (cthickening b (pathHistory v (n + 1)) ∩ ball q.1 q.2)) :
    ∃ s ∈ Ioc (0 : ℝ) (dist (v n) (v (n + 1))),
      IsLeast {t : ℝ | 0 ≤ t ∧ ∃ q ∈ tests,
        H q.2 ≤ volume (cthickening b (partialSweepHistory v n t) ∩ ball q.1 q.2)} s := by
  let ℓ := dist (v n) (v (n + 1))
  let C := (Icc (0 : ℝ) ℓ ×ˢ tests) ∩ {q : ℝ × (Space d × ℝ) |
    H q.2.2 ≤ volume (cthickening b (partialSweepHistory v n q.1) ∩ ball q.2.1 q.2.2)}
  have hC : IsCompact C := (isCompact_Icc.prod hcompact).inter_right
    (isClosed_le (hH.comp continuous_snd.snd) (continuous_thickened_sweep_volume_joint hd v n hb))
  have hne : C.Nonempty := by
    obtain ⟨q, hq, hh⟩ := hend
    refine ⟨(ℓ, q), ⟨⟨dist_nonneg, le_rfl⟩, hq⟩, ?_⟩
    change H q.2 ≤ volume (cthickening b (partialSweepHistory v n ℓ) ∩ ball q.1 q.2)
    simpa only [ℓ, cthickening_partialSweepHistory_end] using hh
  obtain ⟨s, hs⟩ := (hC.image continuous_fst).exists_isLeast (hne.image Prod.fst)
  obtain ⟨⟨t, q⟩, htq, hts⟩ := hs.1
  change t = s at hts
  subst t
  have hfirst : IsLeast {t : ℝ | 0 ≤ t ∧ ∃ q ∈ tests,
      H q.2 ≤ volume (cthickening b (partialSweepHistory v n t) ∩ ball q.1 q.2)} s := by
    refine ⟨⟨htq.1.1.1, q, htq.1.2, htq.2⟩, ?_⟩
    rintro t ⟨ht0, q', hq', hhit⟩
    by_cases htℓ : t ≤ ℓ
    · exact hs.2 ⟨(t, q'), ⟨⟨⟨ht0, htℓ⟩, hq'⟩, hhit⟩, rfl⟩
    · exact htq.1.1.2.trans (le_of_not_ge htℓ)
  have hspos : 0 < s := by
    by_contra h
    have heq : s = 0 := le_antisymm (not_lt.mp h) htq.1.1.1
    have hle := htq.2
    change H q.2 ≤ volume (cthickening b (partialSweepHistory v n s) ∩ ball q.1 q.2) at hle
    rw [heq, partialSweepHistory_zero] at hle
    exact (not_le_of_gt (hstart q htq.1.2)) hle
  exact ⟨s, ⟨hspos, htq.1.1.2⟩, hfirst⟩

/-- Every heavy test during a finite sweep lies in a compact set of test
centers and radii. The cutoffs are derived from the finite completed history;
they are not imposed on the original family of all tests. -/
theorem exists_compact_thickened_sweep_tests {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) (b : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ tests : Set (Space d × ℝ), IsCompact tests ∧
      (∀ q ∈ tests, ρ₀ ≤ q.2) ∧
      ∀ s ∈ Icc (0 : ℝ) (dist (v n) (v (n + 1))),
        ∀ (x : Space d) (ρ : ℝ), ρ₀ ≤ ρ →
          inductionHeavyThreshold d ρ ≤
            volume (cthickening b (partialSweepHistory v n s) ∩ ball x ρ) →
          (x, ρ) ∈ tests := by
  let A := cthickening b (pathHistory v (n + 1))
  have hA : Bornology.IsBounded A := (pathHistory_bounded v (n + 1)).cthickening
  obtain ⟨R, hρR, hR0, hVR⟩ := exists_large_inductionHeavyThreshold hd
    (V := volume A) hA.measure_lt_top.ne ρ₀
  obtain ⟨M, hM⟩ := hA.subset_closedBall (0 : Space d)
  refine ⟨closedBall (0 : Space d) (M + R) ×ˢ Icc ρ₀ R,
    (isCompact_closedBall _ _).prod isCompact_Icc, fun q hq => hq.2.1, ?_⟩
  intro s hs x ρ hρ hheavy
  have hpart : cthickening b (partialSweepHistory v n s) ⊆ A := by
    have hp : partialSweepHistory v n s ⊆ closure (pathHistory v (n + 1)) := by
      rw [closure_pathHistory_succ_eq_closedBall]
      exact union_subset_union subset_closure (closedBall_subset_closedBall
        (max_le hs.2 dist_nonneg))
    simpa only [cthickening_closure] using cthickening_subset_of_subset b hp
  have hvol : volume (cthickening b (partialSweepHistory v n s) ∩ ball x ρ) ≤ volume A :=
    measure_mono (inter_subset_left.trans hpart)
  have hρR' : ρ ≤ R := by
    by_contra h
    have hh := inductionHeavyThreshold_strictMonoOn_positive hd hR0 (lt_of_not_ge h)
    exact (not_lt_of_ge (hheavy.trans hvol)) (hVR.trans hh)
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero
    ((inductionHeavyThreshold_pos hd (hρ₀.trans_le hρ)).trans_le hheavy).ne'
  have hz0 := mem_closedBall.mp (hM (hpart hz.1))
  have hzx := mem_ball.mp hz.2
  have hx0 := dist_triangle x z (0 : Space d)
  rw [dist_comm x z] at hx0
  exact ⟨mem_closedBall.mpr (by linarith), hρ, hρR'⟩

/-- First-hit attainment for ALL centers and EVERY radius above a positive
cutoff. Compactness of the effective test region is proved from finite swept
volume and growth of the original square-root-volume threshold. -/
theorem exists_first_global_thickened_sweep_hit {d : ℕ} (hd : 0 < d)
    (v : Path d) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hstart : ∀ (x : Space d) (ρ : ℝ), ρ₀ ≤ ρ →
      volume (cthickening b (pathHistory v n) ∩ ball x ρ) < inductionHeavyThreshold d ρ)
    (hend : ∃ (x : Space d) (ρ : ℝ), ρ₀ ≤ ρ ∧
      inductionHeavyThreshold d ρ ≤ volume (cthickening b (pathHistory v (n + 1)) ∩ ball x ρ)) :
    ∃ s ∈ Ioc (0 : ℝ) (dist (v n) (v (n + 1))),
      IsLeast {t : ℝ | 0 ≤ t ∧ ∃ (x : Space d) (ρ : ℝ), ρ₀ ≤ ρ ∧
        inductionHeavyThreshold d ρ ≤
          volume (cthickening b (partialSweepHistory v n t) ∩ ball x ρ)} s ∧
      ∀ (x : Space d) (ρ : ℝ), ρ₀ ≤ ρ →
        volume (cthickening b (partialSweepHistory v n s) ∩ ball x ρ) ≤ inductionHeavyThreshold d ρ := by
  obtain ⟨tests, hc, htest, hloc⟩ := exists_compact_thickened_sweep_tests hd v n b hρ₀
  have hend' : ∃ q ∈ tests, inductionHeavyThreshold d q.2 ≤
      volume (cthickening b (pathHistory v (n + 1)) ∩ ball q.1 q.2) := by
    obtain ⟨x, ρ, hρ, hh⟩ := hend
    refine ⟨(x, ρ), hloc _ ⟨dist_nonneg, le_rfl⟩ x ρ hρ ?_, hh⟩
    simpa only [cthickening_partialSweepHistory_end] using hh
  obtain ⟨s, hs, hfirst⟩ := exists_first_compact_thickened_sweep_hit hd v n hb tests hc
    (inductionHeavyThreshold d) (continuous_inductionHeavyThreshold hd)
    (fun q hq => hstart q.1 q.2 (htest q hq)) hend'
  have hf : IsLeast {t : ℝ | 0 ≤ t ∧ ∃ (x : Space d) (ρ : ℝ), ρ₀ ≤ ρ ∧
      inductionHeavyThreshold d ρ ≤
        volume (cthickening b (partialSweepHistory v n t) ∩ ball x ρ)} s := by
    refine ⟨?_, ?_⟩
    · obtain ⟨hs0, q, hq, hh⟩ := hfirst.1
      exact ⟨hs0, q.1, q.2, htest q hq, hh⟩
    · rintro t ⟨ht0, x, ρ, hρ, hh⟩
      by_cases htℓ : t ≤ dist (v n) (v (n + 1))
      · exact hfirst.2 ⟨ht0, (x, ρ), hloc t ⟨ht0, htℓ⟩ x ρ hρ hh, hh⟩
      · exact hs.2.trans (le_of_not_ge htℓ)
  refine ⟨s, hs, hf, ?_⟩
  intro x ρ hρ
  apply thickened_partialSweep_boundary_le hd v n hb x ρ _ hs.1
  intro t ht
  apply lt_of_not_ge
  intro hh
  exact (not_le_of_gt ht.2) (hf.2 ⟨ht.1, x, ρ, hρ, hh⟩)

end Capacity
