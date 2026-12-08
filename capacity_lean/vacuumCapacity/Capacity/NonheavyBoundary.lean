import Capacity.RemoteGrowthUniform

/-! The non-strict volume condition sufficient at a first-heavy boundary.
This is a deterministic condition on a set. No stopping rule is asserted to
supply it, and no Poisson or comparison hypothesis is added.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace Capacity

theorem inductionHeavyThreshold_strictMonoOn_positive {d : ℕ} (hd : 0 < d)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    inductionHeavyThreshold d s < inductionHeavyThreshold d t := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have ht := hs.trans hst
  have hv : volume (ball (0 : Space d) s) < volume (ball (0 : Space d) t) := by
    rw [Measure.addHaar_ball_of_pos volume _ hs, Measure.addHaar_ball_of_pos volume _ ht]
    simp only [finrank_euclideanSpace_fin]
    apply ENNReal.mul_lt_mul_left (measure_ball_pos volume (0 : Space d) zero_lt_one).ne'
      measure_ball_lt_top.ne
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (pow_nonneg hs.le _)).mpr
    exact pow_lt_pow_left₀ hst hs.le (Nat.ne_of_gt hd)
  have hvreal := (ENNReal.toReal_lt_toReal measure_ball_lt_top.ne measure_ball_lt_top.ne).mpr hv
  unfold inductionHeavyThreshold
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hvreal

namespace Parameters

/-- Volume may equal the threshold; unlike `¬ HeavyIn`, this allows its boundary. -/
def centerVolumeBound {d : ℕ} (p : Parameters d) (A : Set (Space d)) : Prop :=
  ∀ ρ : ℝ, 2 * p.r ≤ ρ →
    volume (cthickening (Real.sqrt d) A ∩ ball p.x ρ) ≤ inductionHeavyThreshold d ρ

theorem centerVolumeBound_of_nonheavy {d : ℕ} (p : Parameters d) (A : Set (Space d))
    (hn : ∀ ρ : ℝ, 2 * p.r ≤ ρ → ¬ HeavyIn (inductionHeavyThreshold d) A p.x ρ) :
    p.centerVolumeBound A := fun ρ hρ => (lt_of_not_ge (hn ρ hρ)).le

/-- The local portion is strictly non-heavy at 4r even when the full set only
satisfies a non-strict bound: its thickening fits inside the smaller ball 7r/2. -/
theorem localized_nonheavy_of_centerVolumeBound {d : ℕ} (p : Parameters d)
    (hp : p.AdmissibleScales) (A : Set (Space d)) (hn : p.centerVolumeBound A) :
    ¬ HeavyIn (inductionHeavyThreshold d) (A ∩ ball p.x (3 * p.r)) p.x (4 * p.r) := by
  have hr : 0 < p.r := zero_lt_one.trans_le (p.admissible_scale_bounds hp).1
  have hδr : Real.sqrt d < p.r / 2 := by
    have h := p.inductionMinRadius_le_localRadius hp
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by have := hp.1; omega : 0 < d))
    unfold inductionMinRadius at h
    linarith
  have hsub : cthickening (Real.sqrt d) (A ∩ ball p.x (3 * p.r)) ∩ ball p.x (4 * p.r) ⊆
      cthickening (Real.sqrt d) A ∩ ball p.x (7 * p.r / 2) := by
    rintro z ⟨hz, _⟩
    refine ⟨cthickening_subset_of_subset _ inter_subset_left hz, ?_⟩
    obtain ⟨a, ha, hza⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (by positivity : 0 < p.r / 2) hδr _ hz)
    have hax := mem_ball.mp ha.2
    exact mem_ball.mpr ((dist_triangle z a p.x).trans_lt (by linarith))
  have hm := (measure_mono hsub).trans (hn (7 * p.r / 2) (by linarith))
  have ht := inductionHeavyThreshold_strictMonoOn_positive (show 0 < d by have := hp.1; omega)
    (show 0 < 7 * p.r / 2 by positivity) (show 7 * p.r / 2 < 4 * p.r by linarith)
  exact not_le.mpr (hm.trans_lt ht)

end Parameters
end Capacity
