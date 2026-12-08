import Paper62.EscapeLevelTail
import Paper62.UnbufferedLevelVolume

/-! The two model-specific single-level bounds. For an unfinished query
the active volume through its current radius is bounded by the total at
the next record, which costs at most one additional spending discovery. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical

namespace Capacity.Paper62.ProtectedPolicy

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  {μ : Measure Ω} {cfg : Ω → Configuration d}

theorem escape_spend_rounding_bound {H : ℕ} (hH : 0 < H/2) (evenH : Even H) (K m : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    16*m*(1+(((K+1)/(H/2) : ℕ):ℝ)+u) ≤ 32*m*(1+(K:ℝ)/H+u) := by
    have hdiv := Nat.mul_div_le (K+1) (H/2)
    have hd' : ((H/2 : ℕ):ℝ) * (((K+1)/(H/2) : ℕ):ℝ) ≤ K+1 := by exact_mod_cast hdiv
    have he : (H:ℝ) = 2*((H/2 : ℕ):ℝ) := by
      exact_mod_cast (show H = 2*(H/2) by obtain ⟨t,ht⟩ := evenH; omega)
    have hpos : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hratio : (((K+1)/(H/2) : ℕ):ℝ) ≤ 2*((K:ℝ)/H)+1 := by
      apply (mul_le_mul_iff_left₀ hpos).mp
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ hpos.ne',one_mul,he]
      have hj : (1:ℝ) ≤ ((H/2 : ℕ):ℝ) := by exact_mod_cast hH
      nlinarith

    calc
      _ ≤ (16*m)*(2*(1+(K:ℝ)/H+u)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
theorem buffered_discovery_level_bound (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) (π : ProtectedPolicy d (ball o R) E)
    (ν : Measure E) [IsProbabilityMeasure ν] {U : Set (Space d)} (mU : MeasurableSet U)
    (x : Space d) {r : ℝ} (hr : 4 ≤ r) {m H : ℕ} (hm : 0 < m) (hH : 0 < H/2)
    {p u : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hu : 1 ≤ u) (K : ℕ) :
    let mark : QueryMark d E := fun n s => bufferedActive μ cfg (ball o R) U x r m H (ENNReal.ofReal p) s.2 (π.action n s).1
    let T (v : E × Ω) (n : ℕ) := markedTotals (ball o R) mark n (π.observedPast cfg n v)
    (ν.prod μ) {v | ∃ n, protectedCount (π.queryTrace v.1 (cfg v.2)) n U ≤ K ∧
      16*m*(1+((K/(H/2) : ℕ):ℝ)+u) < p*(1+(T v n).2+(T v n).1)} ≤ 2 * ENNReal.ofReal (Real.exp (-u)) := by
  intro mark T
  let := hp.isProbabilityMeasure
  apply π.escape_level_tail hp hc hd measurableSet_ball isBounded_ball ν mark _ measurableSet_ball mU
    (fun n s => bufferedActive_subset_testBall hd _ _ x hr m H _ s.2 (π.action n s).1) hm hH hp₀ hp₁ _ K hu
  · intro n
    exact measurableSet_bufferedActive hc isBounded_ball mU x r m H _ measurable_fst.snd
      (((π.measurable_action n).comp measurable_fst).fst) measurable_snd
  · intro n s w hw
    exact π.buffered_active_discovery_escape hp hd o R mU x r s.1 s.2 (π.action n s).1 hw.1.1 m H _ hw.2

theorem unbuffered_discovery_level_bound (hp : UnitPoissonCountLaw μ cfg) (hc : Measurable cfg)
    (hd : 0 < d) (o : Space d) (R : ℝ) (π : ProtectedPolicy d (ball o R) E)
    (ν : Measure E) [IsProbabilityMeasure ν] {U Q : Set (Space d)} (mU : MeasurableSet U) (mQ : MeasurableSet Q)
    {m H : ℕ} (hm : 0 < m) (hH : 0 < H/2) {p u : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hu : 1 ≤ u) (K : ℕ) :
    let mark : QueryMark d E := fun n s => unbufferedActive μ cfg (ball o R) U Q m H (ENNReal.ofReal p) s.2 (π.action n s).1
    let T (v : E × Ω) (n : ℕ) := markedTotals (ball o R) mark n (π.observedPast cfg n v)
    (ν.prod μ) {v | ∃ n, protectedCount (π.queryTrace v.1 (cfg v.2)) n U ≤ K ∧
      16*m*(1+((K/(H/2) : ℕ):ℝ)+u) < p*(1+(T v n).2+(T v n).1)} ≤ 2 * ENNReal.ofReal (Real.exp (-u)) := by
  intro mark T
  let := hp.isProbabilityMeasure
  apply π.escape_level_tail hp hc hd measurableSet_ball isBounded_ball ν mark _ mQ mU
    (fun _ _ _ hw => hw.1) hm hH hp₀ hp₁ _ K hu
  · intro n
    exact measurableSet_unbufferedActive hc isBounded_ball mU mQ m H _ measurable_fst.snd
      (((π.measurable_action n).comp measurable_fst).fst) measurable_snd
  · intro n s w hw
    exact π.unbuffered_active_discovery_escape hp hd o R mU mQ s.1 s.2 (π.action n s).1 hw.1.1 m H _ hw.2

def partialHistory {D : Set (Space d)} (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ) (l : ℝ) :=
  prospectiveSweep D (π.history e q n) (π.queryTrace e q n).center l

theorem queryTrace_center {D : Set (Space d)} (π : ProtectedPolicy d D E) (e : E) (q : Configuration d) (n : ℕ) :
    (π.queryTrace e q n).center = (π.action n (e,π.history e q n)).1 := by
  let h := π.history e q n
  let a := π.action n (e,h)
  change (queryRecord a.1 a.2 (protectedSearch (unseenRegion D h) a.1 a.2 q)).center = a.1
  cases protectedSearch (unseenRegion D h) a.1 a.2 q <;> rfl

theorem partial_unbuffered_level_le_active {D : Set (Space d)} (μ : Measure Ω) (cfg : Ω → Configuration d)
    (hb : Bornology.IsBounded D) (hbd : volume (frontier D) = 0) (π : ProtectedPolicy d D E)
    (U Q : Set (Space d)) (m H : ℕ) (p : ℝ≥0∞) (e : E) (q : Configuration d) (n : ℕ) {l : ℝ}
    (hl : l ≤ (π.queryTrace e q n).radius) :
    let mark : QueryMark d E := fun k s => unbufferedActive μ cfg D U Q m H p s.2 (π.action k s).1
    volume (unbufferedLevel μ cfg D U Q (π.partialHistory e q n l) m H p) ≤
      ENNReal.ofReal (markedTotals D mark (n+1) (e,π.history e q (n+1))).1 := by
  intro mark
  let h := π.history e q n
  let a := π.queryTrace e q n
  let W := newlyMarked D mark (e,h) ∩ closedBall a.center a.radius
  have hf : volume W ≠ ∞ := (hb.subset (fun z (hz : z ∈ W) => hz.1.1.1)).measure_lt_top.ne
  change _ ≤ ENNReal.ofReal (markedTotals D mark (n+1) (e,Fin.snoc h a)).1
  rw [markedTotals_snoc]
  change _ ≤ ENNReal.ofReal ((markedTotals D mark n (e,h)).1 + volume.real W)
  rw [ENNReal.ofReal_add (markedTotals_volume_nonneg ..) measureReal_nonneg,Measure.real,ENNReal.ofReal_toReal hf]
  apply (unbuffered_level_volume_step μ cfg D U Q hbd m H p h a.center l).trans
  apply add_le_add (π.unbuffered_level_volume_le_active μ cfg hb hbd U Q m H p e q n)
  apply measure_mono
  have he : a.center = _ := π.queryTrace_center e q n
  exact inter_subset_inter (by rw [he]; exact Subset.rfl) (closedBall_subset_closedBall hl)

theorem protectedCount_succ_le (a : ℕ → ProtectedQuery d) (U : Set (Space d)) (n : ℕ) :
    protectedCount a (n+1) U ≤ protectedCount a n U + 1 := by
  simp only [protectedCount,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_range_succ]
  split_ifs <;> omega

end Capacity.Paper62.ProtectedPolicy
