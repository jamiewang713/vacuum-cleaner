import Paper62.SpatialLocalization
import Paper62.RegionalDiscoveryBound

/-! The below-threshold mass bound following (4.4), including partial queries. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62
variable {d : ℕ}

/-- Volume of the unit thickening plus one atom for each completed discovery. -/
def historyMassMeasure (F : Set (Space d)) (q : ℕ → ProtectedQuery d) (k : ℕ) : Measure (Space d) :=
  volume.restrict (cthickening 1 F) + ∑ i ∈ Finset.range k,
    ((q i).discovery.elim 0 Measure.dirac)

theorem historyMassMeasure_apply (F : Set (Space d)) (q : ℕ → ProtectedQuery d) (k : ℕ)
    {Q : Set (Space d)} (hQ : MeasurableSet Q) :
    historyMassMeasure F q k Q = volume (cthickening 1 F ∩ Q) + protectedCount q k Q := by
  rw [historyMassMeasure,Measure.add_apply,Measure.restrict_apply hQ,inter_comm,
    Measure.finsetSum_apply,protectedCount,Finset.card_eq_sum_ones,Finset.sum_filter]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases h : (q i).discovery with
  | none => simp
  | some y => by_cases hy : y ∈ Q <;> simp [Measure.dirac_apply,indicator,hy]

/-- Identification at every partial query, counting the current discovery
exactly when the query has reached its terminal radius. -/
theorem ProtectedPolicy.partial_history_mass_apply {E : Type*} [MeasurableSpace E]
    {D : Set (Space d)} (π : ProtectedPolicy d D E) (e : E) (q : Configuration d)
    (n : ℕ) (l : ℝ) {Q : Set (Space d)} (hQ : MeasurableSet Q) :
    let tr := π.queryTrace e q
    let F := π.partialHistory e q n l
    historyMassMeasure F tr (if l = (tr n).radius then n+1 else n) Q =
      volume (cthickening 1 F ∩ Q) + π.partialCount e q n l Q :=
  historyMassMeasure_apply _ _ _ hQ

/-- Extract the exact volume premise of (4.4) from a stopped monitored
history mass, allowing the threshold plus one at a discovery. -/
theorem monitor_volume_of_mass_overshoot (F : Set (Space d)) (q : ℕ → ProtectedQuery d)
    (k : ℕ) (z : Space d) (ρ : ℝ) {η : ℝ} (hη : η ≤ 1)
    (hm : historyMassMeasure F q k (ball z ρ) ≤ ENNReal.ofReal (η*ρ^6+1)) :
    volume.real (cthickening 1 F ∩ ball z ρ) ≤ ρ^6+1 := by
  rw [historyMassMeasure_apply _ _ _ measurableSet_ball] at hm
  have h := (le_self_add (a := volume (cthickening 1 F ∩ ball z ρ)) (b := (protectedCount q k (ball z ρ):ℝ≥0∞))).trans hm
  have bound : η*ρ^6+1 ≤ ρ^6+1 := by nlinarith [mul_le_mul_of_nonneg_right hη (show 0 ≤ ρ^6 by positivity)]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal bound)))

/-- An absolute threshold exponent pays for every top-radius monitor and the
factor of three in the sixth power, already in dimension one. -/
theorem monitor_threshold_cost (hd : 0 < d) {C₀ : ℝ} (hC : Real.log (108001*729) ≤ C₀) :
    (108001:ℝ)^d * Real.exp (-C₀*d) * 3^6 ≤ 1 := by
  have h := Real.exp_le_exp.mpr hC
  rw [Real.exp_log (by norm_num)] at h
  have h729 : (729:ℝ) ≤ 729^d := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤729) (show 1 ≤ d from hd))
  have cost : (108001:ℝ)^d*3^6 ≤ Real.exp (C₀*d) := by
    rw [mul_comm C₀,Real.exp_nat_mul]
    calc
      _ ≤ (108001:ℝ)^d*729^d := mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (by positivity)
      _ = ((108001:ℝ)*729)^d := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h d
  rw [neg_mul,Real.exp_neg]
  calc
    _ = ((108001:ℝ)^d*3^6)/Real.exp (C₀*d) := by ring
    _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr cost

/-- The covering by monitors transfers the sixth-power bound to every
central test ball in the full radius interval. -/
theorem mass_le_of_monitored_thresholds (hd : 0 < d) (μ : Measure (Space d)) (o w : Space d)
    (G : Finset (Space d)) (radii : Finset ℝ) {R mesh smin s C₀ : ℝ}
    (hmin : 2 ≤ smin) (htop : smin ≤ R/1000) (hm : mesh ≤ smin/50)
    (hw : dist w o ≤ 1.5*R) (hs : s ∈ Icc smin R)
    (grid : ∀ y ∈ closedBall o (2.7*R), ∃ z ∈ G, dist y z ≤ mesh)
    (htopmem : R/1000 ∈ radii)
    (scales : ∀ t, smin ≤ t → t ≤ R/1000 → ∃ ρ ∈ radii, t ≤ ρ ∧ ρ ≤ 2*t)
    (hC : Real.log (108001*729) ≤ C₀)
    (monitor : ∀ z ∈ G, ∀ ρ ∈ radii, μ (ball z ρ) ≤ ENNReal.ofReal (Real.exp (-C₀*d)*ρ^6)) :
    μ (ball w s) ≤ ENNReal.ofReal (s^6) := by
  have hR : 0 < R := by linarith
  have s₁ := hs.1
  have s₂ := hs.2
  have cover : ∃ (K : Finset (Space d)) (ρ : ℝ), K ⊆ G ∧ (K.card:ℝ) ≤ 108001^d ∧
      ρ ∈ radii ∧ 0 ≤ ρ ∧ ρ ≤ 3*s ∧ ball w s ⊆ ⋃ z ∈ K, ball z ρ := by
    by_cases small : 3*s ≤ R/1000
    · obtain ⟨z,hz,near⟩ := grid w (mem_closedBall.mpr (by linarith))
      obtain ⟨ρ,hρ,lo,hi⟩ := scales (s+smin/50) (by linarith) (by linarith)
      refine ⟨{z},ρ,Finset.singleton_subset_iff.mpr hz,?_,hρ,by linarith,by linarith,?_⟩
      · simp only [Finset.card_singleton,Nat.cast_one]
        exact one_le_pow₀ (by norm_num)
      · intro y hy
        exact mem_iUnion₂.mpr ⟨z,Finset.mem_singleton_self _,mem_ball.mpr
          (by linarith [dist_triangle y w z,mem_ball.mp hy])⟩
    · obtain ⟨K,hK,card,collar⟩ := top_radius_monitor_cover hd o G (hmin.trans htop) (by linarith) grid
      refine ⟨K,R/1000,hK,card,htopmem,by linarith,by linarith,?_⟩
      intro y hy
      apply collar y (mem_ball.mpr (by linarith [dist_triangle y w o,mem_ball.mp hy]))
      exact mem_ball_self (by norm_num)
  obtain ⟨K,ρ,hK,card,hρ,posρ,hi,inc⟩ := cover
  have cost := monitor_threshold_cost hd hC
  have hspos : 0 ≤ s := by linarith
  have realBound : (K.card:ℝ)*(Real.exp (-C₀*d)*ρ^6) ≤ s^6 := by
    calc
      _ ≤ (108001:ℝ)^d*(Real.exp (-C₀*d)*(3*s)^6) := by gcongr
      _ = ((108001:ℝ)^d*Real.exp (-C₀*d)*3^6)*s^6 := by ring
      _ ≤ 1*s^6 := mul_le_mul_of_nonneg_right cost (by positivity)
      _ = _ := one_mul _
  calc
    _ ≤ _ := measure_mono inc
    _ ≤ _ := measure_biUnion_finset_le K _
    _ ≤ ∑ _z ∈ K, ENNReal.ofReal (Real.exp (-C₀*d)*ρ^6) :=
      Finset.sum_le_sum fun z hz => monitor z (hK hz) ρ hρ
    _ = ENNReal.ofReal ((K.card:ℝ)*(Real.exp (-C₀*d)*ρ^6)) := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg K.card),ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal realBound

end Capacity.Paper62
