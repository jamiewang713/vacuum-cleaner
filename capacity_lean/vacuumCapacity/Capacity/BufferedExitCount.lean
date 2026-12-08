import Capacity.BufferedExitControl

/-! A common short-jump event gives at least sqrt(L)/(40d) distinct
buffered last-exit indices. This is a deterministic gain in the prospective
integrated comparison, not an assumed route probability. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical
namespace Capacity.Parameters

def bufferedExitCount {d : ℕ} (p : Parameters d) : ℕ := ⌊p.a / (4 * Real.sqrt p.L)⌋₊

def bufferedExitLevel {d : ℕ} (p : Parameters d) (j : ℕ) : ℝ :=
  p.L - p.a / 2 + (j : ℝ) * Real.sqrt p.L

theorem bufferedExitCount_lower {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ))) :
    Real.sqrt p.L / (40 * (d : ℝ)) ≤ (p.bufferedExitCount : ℝ) := by
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have hs : 0 < Real.sqrt p.L := Real.sqrt_pos.mpr hL
  have hroot := p.sqrt_L_le_quarter_buffer hp hd ha
  have hx : 1 ≤ p.a / (4 * Real.sqrt p.L) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hq : 1 ≤ p.bufferedExitCount := Nat.le_floor (by simpa using hx)
  have hqR : (1 : ℝ) ≤ p.bufferedExitCount := by exact_mod_cast hq
  have hf := Nat.lt_floor_add_one (p.a / (4 * Real.sqrt p.L))
  have he : p.a / (4 * Real.sqrt p.L) / 2 = Real.sqrt p.L / (40 * (d : ℝ)) := by
    rw [ha]
    have hs2 := Real.sq_sqrt hL.le
    field_simp
    nlinarith
  rw [← he]
  change p.a / (4 * Real.sqrt p.L) / 2 ≤ (⌊p.a / (4 * Real.sqrt p.L)⌋₊ : ℝ)
  change (1 : ℝ) ≤ (⌊p.a / (4 * Real.sqrt p.L)⌋₊ : ℝ) at hqR
  linarith

theorem bufferedExitLevel_bounds {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    {j : ℕ} (hj : j < p.bufferedExitCount) :
    p.L - p.a / 2 ≤ p.bufferedExitLevel j ∧
      p.bufferedExitLevel j + Real.sqrt p.L ≤ p.L := by
  have hL : 0 < p.L := zero_lt_one.trans_le (p.admissible_scale_bounds hp).2.1
  have ha0 : 0 ≤ p.a := by rw [ha]; exact (p.chosen_buffer_bounds hp).1.le
  have hs := p.sqrt_L_le_quarter_buffer hp hd ha
  have hjR : (j : ℝ) ≤ (p.bufferedExitCount : ℝ) := by exact_mod_cast Nat.le_of_lt hj
  have hf : (p.bufferedExitCount : ℝ) ≤ p.a / (4 * Real.sqrt p.L) :=
    Nat.floor_le (by positivity)
  have hm := (le_div_iff₀ (show 0 < 4 * Real.sqrt p.L by positivity)).mp (hjR.trans hf)
  unfold bufferedExitLevel
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · nlinarith

theorem bufferedExitControl_strictMono {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (v : Path d) (A : Set (Space d)) {J : ℕ} (hstart : v 0 ∈ A)
    (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hcontrol : v ∈ p.bufferedExitControl A J) :
    StrictMono (fun j : Fin p.bufferedExitCount =>
      lastExitWithin v (cthickening (p.bufferedExitLevel j) A) J) := by
  intro i j hij
  obtain ⟨hi, hiL⟩ := p.bufferedExitLevel_bounds hp hd ha i.isLt
  obtain ⟨hj, hjL⟩ := p.bufferedExitLevel_bounds hp hd ha j.isLt
  have hgeom := p.bufferedExitControl_level hp ha v A hstart hJ hcontrol hj hjL
  have hNhalf := (p.localExitTime_bounds hp).2.2.2.1
  have haL : p.a ≤ p.L := by
    have hh := (p.chosen_buffer_bounds hp).2.2
    change p.L / 2 ≤ p.L - p.L / (5 * (d : ℝ)) at hh
    rw [ha]
    linarith [zero_le_one.trans (p.admissible_scale_bounds hp).2.1]
  have hi0 : 0 ≤ p.bufferedExitLevel i := by
    have ha0 : 0 ≤ p.a := by rw [ha]; exact (p.chosen_buffer_bounds hp).1.le
    linarith
  have hgap : p.bufferedExitLevel i + Real.sqrt p.L ≤ p.bufferedExitLevel j := by
    have hijR : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
    unfold bufferedExitLevel
    nlinarith [mul_le_mul_of_nonneg_right hijR (Real.sqrt_nonneg p.L)]
  -- Only jumps before the bounded exit index are needed; truncate the horizon.
  have hm := lastExitWithin_mono v
    (cthickening_mono (by linarith [Real.sqrt_nonneg p.L] :
      p.bufferedExitLevel i ≤ p.bufferedExitLevel j) A) J
  apply lt_of_le_of_ne hm
  intro heq
  let θ := lastExitWithin v (cthickening (p.bufferedExitLevel i) A) J
  have hpos : 0 < θ := lastExitWithin_pos _ _ _
  have htN : θ ≤ ⌊p.r ^ 2 / 2⌋₊ := (hm.trans hgeom.2.1).trans hNhalf
  have hprev := lastExitWithin_predecessor_mem (H := J)
    (self_subset_cthickening A hstart : v 0 ∈ cthickening (p.bufferedExitLevel i) A)
  have hstep : dist (v (θ - 1)) (v θ) ≤ Real.sqrt p.L := by
    simpa only [Nat.sub_add_cancel hpos] using hcontrol.2.2.1 (θ - 1) (by omega)
  have hmem := mem_larger_cthickening_of_short_step (Real.sqrt_nonneg p.L) hi0 hprev hstep
  have hmem₂ : v θ ∈ cthickening (p.bufferedExitLevel j) A :=
    cthickening_mono (by linarith : Real.sqrt p.L + p.bufferedExitLevel i ≤ p.bufferedExitLevel j) A hmem
  exact no_return_after_lastExitWithin heq.ge (htN.trans hJ) hmem₂

theorem bufferedExitControl_many_times {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (hd : 1000 ≤ d) (ha : p.a = p.L / (5 * (d : ℝ)))
    (v : Path d) (A : Set (Space d)) {J : ℕ} (hstart : v 0 ∈ A)
    (hJ : ⌊p.r ^ 2 / 2⌋₊ ≤ J) (hcontrol : v ∈ p.bufferedExitControl A J) :
    ∃ S : Finset ℕ, Real.sqrt p.L / (40 * (d : ℝ)) ≤ (S.card : ℝ) ∧
      ∀ t ∈ S, ⌊p.L ^ (1 / 3 : ℝ)⌋₊ < t ∧ t ≤ p.localExitTime ∧
        v t ∈ cthickening p.L A \ p.obstacle A ∧ v t ∈ ball p.x (2 * p.r) ∧
        (∀ k : ℕ, t ≤ k → k ≤ J → ∀ z : Space d, dist (v k) z ≤ p.a / 4 →
          ENNReal.ofReal (p.a / 4) < infEDist z (p.obstacle A)) := by
  let f := fun j : Fin p.bufferedExitCount => lastExitWithin v (cthickening (p.bufferedExitLevel j) A) J
  have hinj : Function.Injective f := (p.bufferedExitControl_strictMono hp hd ha v A hstart hJ hcontrol).injective
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simpa using p.bufferedExitCount_lower hp hd ha
  · intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hj, hjL⟩ := p.bufferedExitLevel_bounds hp hd ha j.isLt
    exact p.bufferedExitControl_level hp ha v A hstart hJ hcontrol hj hjL

end Capacity.Parameters
