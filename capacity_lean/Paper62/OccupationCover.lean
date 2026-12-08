import Paper62.CutoffSeparatedVisits
import Capacity.PoissonOccupancyGrid

/-! A finite family of deterministic balls detecting the first sparsity
violation. We reuse the existing Euclidean occupation grid and integer radii. -/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Classical Topology

namespace Capacity.Paper62

theorem cutoffRun_dist_start {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (s : Space d × Set (Space d))
    (q : ℕ → Configuration d) (e : ℕ → sphere (0 : Space d) 1) (n : ℕ) :
    dist (cutoffRun a s q e n).1 s.1 ≤ n*(1.05*a) := by
  induction n with
  | zero => simp [cutoffRun]
  | succ n ih =>
    have h := (cutoffStep_invariants ha (cutoffRun a s q e n) (q n) (e n)).1
    change dist (cutoffRun a s q e (n+1)).1 (cutoffRun a s q e n).1 ≤ 1.05*a at h
    exact (dist_triangle _ (cutoffRun a s q e n).1 _).trans (by
      push_cast; linarith only [h,ih])

/-- A violating ball forces overcrowding in a deterministic grid ball by
the first violation. Integer radii suffice since the radius is at least one.
The grid used here has exactly `(4*d*(2*n+1)+3)^d` possible centers. -/
theorem first_violation_grid_ball {d n : ℕ} (hd : 0 < d) {a H : ℝ} (ha : 0 < a) (hH : 1 ≤ H)
    (W : Path d) (hW : ∀ i ≤ n, dist (W i) 0 ≤ (2*n+1 : ℕ)*a)
    (hbad : ¬ sparsePositions a H W n) :
    ∃ g ∈ occupancyGridIndices d (2*n+1), ∃ s ∈ Finset.Icc 1 (4*(n+1)), ∃ t ≤ n,
      (∀ i < t, sparsePositions a H W i) ∧
      H*((s : ℝ)/4)^4 < (((Finset.range (t+1)).filter
        (fun i => W i ∈ ball (occupancyGridCenter 0 a g) ((s : ℝ)*a))).card : ℝ) := by
  have hex : ∃ i, ¬ sparsePositions a H W i := ⟨n,hbad⟩
  let t := Nat.find hex
  have ht : t ≤ n := Nat.find_min' hex hbad
  have hprev (i : ℕ) (hi : i < t) : sparsePositions a H W i := not_not.mp (Nat.find_min hex hi)
  have hviol : ¬ sparsePositions a H W t := Nat.find_spec hex
  change ¬ ∀ x u, 1 ≤ u → _ at hviol
  push Not at hviol
  obtain ⟨x,r,hr,hcount⟩ := hviol
  let I := (Finset.range (t+1)).filter (fun i => dist (W i) x < r*a)
  change H*r^4 < (I.card : ℝ) at hcount
  have hr₄ : r ≤ r^4 := by simpa only [pow_one] using pow_le_pow_right₀ hr (by norm_num : 1 ≤ 4)
  have hr' : r < n+1 := by
    have hcard : I.card ≤ t+1 := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    have hh : r^4 ≤ H*r^4 := le_mul_of_one_le_left (by positivity) hH
    calc r ≤ _ := hr₄.trans hh
         _ < (I.card : ℝ) := hcount
         _ ≤ n+1 := by exact_mod_cast (hcard.trans (by omega : t+1 ≤ n+1))
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < I.card by
    by_contra! h
    have : I.card = 0 := by omega
    rw [this,Nat.cast_zero] at hcount
    exact hcount.not_ge (by positivity))
  obtain ⟨hit,hix⟩ := Finset.mem_filter.mp hi
  have hin : i ≤ n := by have := Finset.mem_range.mp hit; omega
  obtain ⟨g,hg,hig⟩ := occupancyGrid_center_covers hd 0 (2*n+1) ha (W i) (hW i hin)
  let s := ⌈2*r+1⌉₊
  have hs₁ : 2*r+1 ≤ s := Nat.le_ceil _
  have hs₂ : (s : ℝ) < 2*r+1+1 := Nat.ceil_lt_add_one (by positivity)
  have hs₀ : 1 ≤ s := by exact_mod_cast (by linarith : (1 : ℝ) ≤ s)
  have hsn : s ≤ 4*(n+1) := by exact_mod_cast (by linarith : (s : ℝ) ≤ 4*((n : ℝ)+1))
  have hsub : I ⊆ (Finset.range (t+1)).filter
      (fun j => W j ∈ ball (occupancyGridCenter 0 a g) ((s : ℝ)*a)) := by
    intro j hj
    obtain ⟨hjt,hjx⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjt,?_⟩
    have hij := dist_triangle (W j) x (W i)
    rw [dist_comm x (W i)] at hij
    have hjg := dist_triangle (W j) (W i) (occupancyGridCenter 0 a g)
    change dist (W j) (occupancyGridCenter 0 a g) < _
    have hh := mul_le_mul_of_nonneg_right hs₁ ha.le
    linarith only [hh,ha,hij,hjg,hig,hjx,hix]
  refine ⟨g,hg,s,Finset.mem_Icc.mpr ⟨hs₀,hsn⟩,t,ht,hprev,?_⟩
  have hs₄ : ((s : ℝ)/4)^4 ≤ r^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  exact ((mul_le_mul_of_nonneg_left hs₄ (by linarith)).trans_lt hcount).trans_le (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- Union bound over all possible centers and radii at the first violation.
The single scalar condition on the visit count is independent of the ball. -/
theorem cutoff_occupation_grid_bound.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      ∀ h₁ : ℝ, 0 ≤ h₁ → h₁ ≤ h₀ → ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {config : Ω → Configuration d}, UnitPoissonCountLaw μ config → Measurable config →
      ∀ n : ℕ, let a := unitVolumeRadius d
      let Y := sampledCutoffRun a config
      let π := cutoffInnovationLaw hd μ
      (∀ j, d^100 ≤ j → j < n → π {w | ‖(Y (0,∅) w j).1‖ ≤ a*(j : ℝ)^(1/4 : ℝ)} ≤
        ENNReal.ofReal (((j : ℝ)^10)⁻¹)) →
      ∀ k : ℕ, (k : ℝ)*((d : ℝ)^100+82)+2 ≤ Real.exp (h₁*d)/256 →
      π {w | ¬ sparsePositions a (Real.exp (h₁*d)) (fun i => (Y (0,∅) w i).1) n} ≤
        ((4*d*(2*n+1)+3 : ℕ) : ℝ≥0∞)^d * (4*(n+1) : ℕ) * (1/4 : ℝ≥0∞)^k := by
  obtain ⟨h₀,hpos,hstop⟩ := cutoff_stopped_ball_occupation.{u}
  refine ⟨h₀,hpos,?_⟩
  filter_upwards [hstop] with d hstop
  intro hd h₁ h₁₀ hh Ω _ μ _ config hp hc n a Y π hret k hk
  let H := Real.exp (h₁*d)
  let G := occupancyGridIndices d (2*n+1)
  let S := Finset.Icc 1 (4*(n+1))
  let L (s : ℕ) := ⌈(d : ℝ)^100+(2*(s : ℝ)+1)^4⌉₊
  let E (g : Fin d → ℤ) (s : ℕ) := {w | stoppedBallVisitsAbove a H n (occupancyGridCenter 0 a g)
    s (k*L s+2) (fun i => (Y (0,∅) w i).1)}
  have hsub : {w | ¬ sparsePositions a H (fun i => (Y (0,∅) w i).1) n} ⊆ ⋃ g ∈ G, ⋃ s ∈ S, E g s := by
    intro w hw
    have hW (i : ℕ) (hi : i ≤ n) : dist (Y (0,∅) w i).1 0 ≤ (2*n+1 : ℕ)*a := by
      apply (cutoffRun_dist_start (unitVolumeRadius_pos d).le (0,∅) (fun j => config (w j).1) (fun j => (w j).2) i).trans
      push_cast
      have hi' : (i : ℝ) ≤ n := Nat.cast_le.mpr hi
      nlinarith only [mul_le_mul_of_nonneg_right hi' (unitVolumeRadius_pos d).le,
        mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (unitVolumeRadius_pos d).le, unitVolumeRadius_pos d]
    obtain ⟨g,hg,s,hs,t,ht,hpre,hmany⟩ := first_violation_grid_ball hd (unitVolumeRadius_pos d)
      (Real.one_le_exp (by positivity)) _ hW hw
    have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    have hs₄ : (1 : ℝ) ≤ (s : ℝ)^4 := one_le_pow₀ hs₁
    have hL : (L s : ℝ) ≤ ((d : ℝ)^100+82)*(s : ℝ)^4 := by
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (d : ℝ)^100+(2*(s : ℝ)+1)^4)).le
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(s : ℝ)+1)
        (by linarith : 2*(s : ℝ)+1 ≤ 3*s) 4
      have hm := mul_le_mul_of_nonneg_left hs₄ (show 0 ≤ (d : ℝ)^100 by positivity)
      dsimp [L]; nlinarith only [hceil,hpow,hm,hs₄]
    have hk' : ((k*L s+2 : ℕ) : ℝ) ≤ H*((s : ℝ)/4)^4 := by
      push_cast
      have h₁' := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      have h₂' := mul_le_mul_of_nonneg_right hk (show 0 ≤ (s : ℝ)^4 by positivity)
      dsimp [H]
      linarith only [h₁',h₂',hs₄]
    exact mem_iUnion₂.mpr ⟨g,hg,mem_iUnion₂.mpr ⟨s,hs,t,ht,hpre,by exact_mod_cast hk'.trans_lt hmany⟩⟩
  have hball (g : Fin d → ℤ) (s : ℕ) (hs : s ∈ S) : π (E g s) ≤ (1/4 : ℝ≥0∞)^k :=
    hstop hd h₁ hh hp hc n hret _ s (by exact_mod_cast (Finset.mem_Icc.mp hs).1) k
  apply ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
  apply (Finset.sum_le_sum (fun g _ => (measure_biUnion_finset_le (μ := π) S (E g)).trans
    (Finset.sum_le_sum (fun s hs => hball g s hs)))).trans
  simp [G,S,occupancyGridIndices_card,nsmul_eq_mul,Nat.card_Icc, mul_assoc]

end Capacity.Paper62
