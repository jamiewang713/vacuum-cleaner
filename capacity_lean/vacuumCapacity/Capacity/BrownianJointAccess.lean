import Capacity.BrownianOffDiagonal
import Capacity.BrownianThreeDimensionalHitting
import Capacity.BrownianConfinementBlocks
import Capacity.BrownianGaussianBox

/-! Joint return and endpoint bounds, retaining the endpoint volume factor.
First-hit cells use their actual deterministic prefixes; future increments
are independent by the Brownian law, including a zero remaining horizon. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

/-- Spatial separation sufficient for a prescribed remote-return tolerance. -/
def brownianRemoteFactor (ε : ℝ) : ℝ :=
  1 + Real.sqrt ((⌈(64000 / ε) ^ 2⌉₊ : ℝ) / (6 * ε))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {B : Fin 3 → ℝ≥0 → Ω → ℝ}

theorem brownian_cube_endpoint_density_lower
    {d : ℕ} {V : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily V P) {t : ℝ≥0} (ht : 0 < t)
    (q : Fin d → ℝ) {w : ℝ} (hw : 0 < w)
    (hnear : ∀ i, |q i| + w ≤ Real.sqrt t) :
    (w / (4 * Real.sqrt t)) ^ d ≤
      P.real {ω | (fun i ↦ V i t ω) ∈ coordinateCube q w} := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let I := fun i ↦ Icc (q i - w) (q i + w)
  have hind := hB.independent_coordinates.comp (fun _ f ↦ f t) (fun _ ↦ measurable_pi_apply t)
  have heq : {ω | (fun i ↦ V i t ω) ∈ coordinateCube q w} =
      ⋂ i : Fin d, (V i t) ⁻¹' I i := by
    ext ω
    simp only [coordinateCube, mem_ofPred_eq, mem_iInter, mem_preimage, I, mem_Icc, abs_le]
    exact forall_congr' fun i ↦ by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hm := hind.measure_inter_preimage_eq_mul Finset.univ (sets := I) (fun _ _ ↦ measurableSet_Icc)
  simp only [Finset.mem_univ, iInter_true, Function.comp_def] at hm
  have hi i : w / (4 * Real.sqrt t) ≤ (P ((V i t) ⁻¹' I i)).toReal := by
    change _ ≤ P.real {ω | V i t ω ∈ Icc (q i - w) (q i + w)}
    rw [((hB.coordinate i).toIsPreBrownianReal.hasLaw_eval t).measureReal_eq
      (p := fun v ↦ v ∈ Icc (q i - w) (q i + w)) measurableSet_Icc]
    apply le_trans _ (gaussian_interval_mass_lower ht hw (hnear i))
    calc
      _ = 2 * w * (1 / 8) / Real.sqrt t := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left gaussianUnitDensityFloor_ge_eighth (by positivity))
        (Real.sqrt_nonneg _)
  rw [heq, Measure.real, hm, ENNReal.toReal_prod]
  calc
    _ = ∏ _i : Fin d, w / (4 * Real.sqrt t) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ by positivity) (fun i _ ↦ hi i)

theorem brownian_three_cube_hit_and_endpoint_upper
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (z q : Fin 3 → ℝ) {r w D : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hD : 0 < D) (hfar : D ≤ |q 0 - z 0|) (hsmall : 2 * (w + r) ≤ D) (N : ℕ) :
    P.real ({ω | ∃ n : ℕ, n ≤ N ∧ (fun i ↦ B i n ω) ∈ coordinateCube z r} ∩
      {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w}) ≤
      (1024 * (w + r) ^ 3 / D ^ 3) *
        P.real {ω | ∃ n : ℕ, n ≤ N ∧ (fun i ↦ B i n ω) ∈ coordinateCube z r} := by
  classical
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let X : ℕ → Ω → (Fin 3 → ℝ) := fun n ω i ↦ B i n ω
  let C := discreteFirstHitCell X (coordinateCube z r) 0
  let F : Set Ω := {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w}
  let G : ℕ → Set Ω := fun n ↦
    {ω | (fun i ↦ B i N ω - B i n ω) ∈ coordinateCube (q - z) (w + r)}
  let H : Set Ω := {ω | ∃ n : ℕ, n ≤ N ∧ X n ω ∈ coordinateCube z r}
  let c : ℝ := 1024 * (w + r) ^ 3 / D ^ 3
  have hXm n : Measurable (X n) := measurable_pi_lambda _ fun i ↦ hBm i n
  have hCm n : MeasurableSet (C n) :=
    discreteFirstHitCell_measurable (coordinateCube_measurable z r) 0 n (fun k _ ↦ hXm k)
  have hFm : MeasurableSet F := (hXm N) (coordinateCube_measurable q w)
  have hcharge n (hn : n ≤ N) : P.real (C n ∩ F) ≤ c * P.real (C n) := by
    let t : ℝ≥0 := n
    let Δ : ℝ≥0 := (N : ℝ≥0) - t
    let V : Fin 3 → ℝ≥0 → Ω → ℝ := fun i s ω ↦ B i (t + s) ω - B i t ω
    have hnb : t ≤ (N : ℝ≥0) := by change (n : ℝ≥0) ≤ (N : ℝ≥0); exact_mod_cast hn
    have ht : t + Δ = (N : ℝ≥0) := add_tsub_cancel_of_le hnb
    have he : {ω | (fun i ↦ V i Δ ω) ∈ coordinateCube (q - z) (w + r)} = G n := by
      simp only [V, ht, t, G]
    have hupper : P.real (G n) ≤ c := by
      rw [← he]
      exact brownian_three_cube_off_diagonal (hB.shift t) Δ (q - z)
        (add_nonneg hw hr) hD hfar hsmall
    have hCp : MeasurableSet[brownianFamilyPast B t] (C n) := by
      let : MeasurableSpace Ω := brownianFamilyPast B t
      apply discreteFirstHitCell_measurable (coordinateCube_measurable z r) 0 n
      intro k hk
      exact measurable_pi_lambda _ fun i ↦ brownianFamilyPast_eval
        (by change (k : ℝ≥0) ≤ (n : ℝ≥0); exact_mod_cast hk) i
    let mf := MeasurableSpace.comap (fun ω (q : Fin 3 × ℝ≥0) ↦ V q.1 q.2 ω) inferInstance
    have hGp : MeasurableSet[mf] (G n) := by
      rw [← he]
      apply (measurable_pi_lambda _ (fun i ↦
        (measurable_pi_apply (i, Δ)).comp
          (comap_measurable (fun ω (q : Fin 3 × ℝ≥0) ↦ V q.1 q.2 ω))))
        (coordinateCube_measurable (q - z) (w + r))
    have hind := (hB.indep_future_past (mΩ := mΩ) t).meas_inter hGp hCp
    have hprod : P.real (C n ∩ G n) = P.real (G n) * P.real (C n) := by
      rw [inter_comm]
      change (P (G n ∩ _)).toReal = _
      rw [hind, ENNReal.toReal_mul]
      rfl
    have hsub : C n ∩ F ⊆ C n ∩ G n := by
      intro ω hω
      refine ⟨hω.1, fun i ↦ ?_⟩
      have hlocal := hω.1.2.1 i
      have hend := hω.2 i
      change |B i n ω - z i| ≤ r at hlocal
      change |B i N ω - q i| ≤ w at hend
      change |B i N ω - B i n ω - (q i - z i)| ≤ w + r
      calc
        _ = |(B i N ω - q i) - (B i n ω - z i)| := by congr 1; ring
        _ ≤ |B i N ω - q i| + |B i n ω - z i| := abs_sub _ _
        _ ≤ w + r := add_le_add hend hlocal
    exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans
      (hprod.trans_le (mul_le_mul_of_nonneg_right hupper measureReal_nonneg))
  have hCd : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint C := by
    intro i _ j _ hij
    exact discreteFirstHitCell_disjoint X (coordinateCube z r) 0 hij
  have hCGd : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint (fun n ↦ C n ∩ F) := by
    intro i hi j hj hij
    exact (hCd hi hj hij).mono inter_subset_left inter_subset_left
  have hHeq : (⋃ n ∈ Finset.range (N + 1), C n) = H := by
    simpa only [C, H, zero_le, true_and] using discreteFirstHitCell_union X (coordinateCube z r) 0 N
  have hCeq : P.real H = ∑ n ∈ Finset.range (N + 1), P.real (C n) := by
    rw [← hHeq]
    exact measureReal_biUnion_finset hCd (fun n _ ↦ hCm n)
  have hFeq : (⋃ n ∈ Finset.range (N + 1), C n ∩ F) = H ∩ F := by
    rw [← hHeq]
    simp only [iUnion_inter]
  change P.real (H ∩ F) ≤ c * P.real H
  rw [← hFeq, measureReal_biUnion_finset hCGd (fun n _ ↦ (hCm n).inter hFm), hCeq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn ↦ hcharge n (by simpa using Finset.mem_range.mp hn)

theorem brownian_three_cube_remote_scale_bound
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (z : Fin 3 → ℝ) {r A : ℝ} (hr : 4 ≤ r) (hA : 1 < A)
    (i : Fin 3) (hfar : A * r ≤ |z i|) {J : ℕ} (hJ : 0 < J) (H : ℕ) :
    P.real {ω | ∃ n : ℕ, n ≤ H ∧ (fun j ↦ B j n ω) ∈ coordinateCube z r} ≤
      (J : ℝ) / (12 * (A - 1) ^ 2) + 32000 / Real.sqrt (J : ℝ) := by
  have hr0 : 0 < r := by linarith
  have hA0 : 0 < A - 1 := by linarith
  let K : ℕ := ⌊r ^ 2 / 12⌋₊
  have hbase : 1 ≤ r ^ 2 / 12 := by nlinarith
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using hbase)
  have hK : 0 < K := by omega
  have hKle : (K : ℝ) ≤ r ^ 2 / 12 := Nat.floor_le (by positivity)
  have hKmin : r ^ 2 / 24 ≤ (K : ℝ) := by
    have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hf := Nat.lt_floor_add_one (r ^ 2 / 12)
    change r ^ 2 / 12 < (K : ℝ) + 1 at hf
    linarith
  have hdist : (A - 1) * r ≤ |z i| - r := by nlinarith
  have hdist0 : 0 < |z i| - r := lt_of_lt_of_le (mul_pos hA0 hr0) hdist
  have hearly : (J : ℝ) * K / (|z i| - r) ^ 2 ≤ (J : ℝ) / (12 * (A - 1) ^ 2) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hdist0) (by positivity : 0 < 12 * (A - 1) ^ 2)).mpr
    have hs := pow_le_pow_left₀ (mul_nonneg hA0.le hr0.le) hdist 2
    calc
      _ = (J : ℝ) * ((12 * K) * (A - 1) ^ 2) := by ring
      _ ≤ (J : ℝ) * (r ^ 2 * (A - 1) ^ 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : 12 * (K : ℝ) ≤ r ^ 2) (sq_nonneg _)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hs]) (by positivity)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hsqrt : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK0
  have hratio : r / Real.sqrt (K : ℝ) ≤ 5 := by
    apply (div_le_iff₀ hsqrt).mpr
    apply (sq_le_sq₀ hr0.le (by positivity : 0 ≤ 5 * Real.sqrt (K : ℝ))).mp
    rw [mul_pow, Real.sq_sqrt hK0.le]
    nlinarith
  have hpower : r ^ 3 * (K : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 125 := by
    have he : (Real.sqrt (K : ℝ)) ^ 3 = (K : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
      norm_num
    rw [Real.rpow_neg hK0.le, ← he, ← div_eq_mul_inv, ← div_pow]
    have hp := pow_le_pow_left₀ (show 0 ≤ r / Real.sqrt (K : ℝ) by positivity) hratio 3
    norm_num at hp
    exact hp
  have hlate : 256 * r ^ 3 * (K : ℝ) ^ (-(3 / 2 : ℝ)) * (J : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      32000 / Real.sqrt (J : ℝ) := by
    rw [Real.rpow_neg (Nat.cast_nonneg J), ← Real.sqrt_eq_rpow]
    change (256 * r ^ 3 * (K : ℝ) ^ (-(3 / 2 : ℝ))) / Real.sqrt (J : ℝ) ≤ _
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    nlinarith
  have h := brownian_three_cube_remote_hit_bound hB hBm z hr0 hK hJ
    (by nlinarith : 6 * (K : ℝ) ≤ r ^ 2) i (by linarith) H
  exact h.trans (add_le_add hearly hlate)

/-- Arbitrarily small remote-return probability, with an explicit spatial
threshold depending only on the requested probability. -/
theorem brownian_three_cube_remote_epsilon
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    {ε : ℝ} (hε : 0 < ε) (z : Fin 3 → ℝ) {r : ℝ} (hr : 4 ≤ r)
    (i : Fin 3)
    (hfar : brownianRemoteFactor ε * r ≤ |z i|)
    (H : ℕ) :
    P.real {ω | ∃ n : ℕ, n ≤ H ∧ (fun j ↦ B j n ω) ∈ coordinateCube z r} ≤ ε := by
  let J : ℕ := ⌈(64000 / ε) ^ 2⌉₊
  have hJbase : (64000 / ε) ^ 2 ≤ (J : ℝ) := Nat.le_ceil _
  have hJreal : (0 : ℝ) < J := lt_of_lt_of_le (sq_pos_of_pos (by positivity)) hJbase
  have hJ : 0 < J := by exact_mod_cast hJreal
  let A : ℝ := 1 + Real.sqrt ((J : ℝ) / (6 * ε))
  have hfrac : 0 < (J : ℝ) / (6 * ε) := by positivity
  have hA : 1 < A := by dsimp [A]; linarith [Real.sqrt_pos.mpr hfrac]
  have hearly : (J : ℝ) / (12 * (A - 1) ^ 2) = ε / 2 := by
    simp only [A, add_sub_cancel_left, Real.sq_sqrt hfrac.le]
    field_simp
    ring
  have hsqrt : 64000 / ε ≤ Real.sqrt (J : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hJreal.le]
    exact hJbase
  have hlate : 32000 / Real.sqrt (J : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hJreal)).mpr
    have hh := (div_le_iff₀ hε).mp hsqrt
    nlinarith
  have h := brownian_three_cube_remote_scale_bound hB hBm z hr hA i hfar hJ H
  rw [hearly] at h
  linarith

/-- Positive endpoint access with local-cube avoidance. All probability
estimates are proved above; the inputs are only Brownian data and geometry.
The avoidance concerns integer observations, as required for the cleaner. -/
theorem brownian_three_cube_avoiding_endpoint_lower_of_density
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    {M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hκM : κ ≤ gaussianBoxDensityFloor M)
    (z q : Fin 3 → ℝ) {r w D : ℝ} (hr : 4 ≤ r) (hw : 0 < w)
    (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor (κ ^ 3 / 131072) * r ≤ |z 0|)
    (hfar : D ≤ |q 0 - z 0|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |q i| + w ≤ M * Real.sqrt (N : ℝ)) :
    (2 * κ * w / Real.sqrt (N : ℝ)) ^ 3 / 2 ≤
      P.real {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w ∧
        ∀ n : ℕ, n ≤ N → (fun i ↦ B i n ω) ∉ coordinateCube z r} := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  have ht : (0 : ℝ≥0) < N := by exact_mod_cast hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  have hr0 : 0 ≤ r := by linarith
  let F : Set Ω := {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w}
  let H : Set Ω := {ω | ∃ n : ℕ, n ≤ N ∧ (fun i ↦ B i n ω) ∈ coordinateCube z r}
  let v : ℝ := (w / Real.sqrt (N : ℝ)) ^ 3
  let c : ℝ := 1024 * (w + r) ^ 3 / D ^ 3
  have hHm : MeasurableSet H := by
    simp only [H, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun n ↦ (MeasurableSet.const _).inter
      ((measurable_pi_lambda _ fun i ↦ hBm i n) (coordinateCube_measurable z r))
  have hend : 8 * κ ^ 3 * v ≤ P.real F := by
    have he := brownian_cube_endpoint_density_lower_of_radius hB ht hM hκ hκM q hw hnear
    convert he using 1
    dsimp [v, F]
    push_cast
    ring
  have hreturn : P.real H ≤ κ ^ 3 / 131072 :=
    brownian_three_cube_remote_epsilon hB hBm (by positivity) z hr 0 hremote N
  have hjoint : P.real (H ∩ F) ≤ c * P.real H :=
    brownian_three_cube_hit_and_endpoint_upper hB hBm z q hr0 hw.le hD hfar hsmall N
  have hratio : (w + r) / D ≤ 8 * (w / Real.sqrt (N : ℝ)) := by
    calc
      _ ≤ 2 * w / D := div_le_div_of_nonneg_right (by linarith) hD.le
      _ = (8 * w) / (4 * D) := by ring
      _ ≤ (8 * w) / Real.sqrt (N : ℝ) := div_le_div_of_nonneg_left (by positivity) hs hsep
      _ = _ := by ring
  have hc : c ≤ 524288 * v := by
    have hp := pow_le_pow_left₀ (show 0 ≤ (w + r) / D by positivity) hratio 3
    calc
      _ = 1024 * ((w + r) / D) ^ 3 := by dsimp [c]; ring
      _ ≤ 1024 * (8 * (w / Real.sqrt (N : ℝ))) ^ 3 := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = _ := by dsimp [v]; ring
  have hbad : P.real (H ∩ F) ≤ 4 * κ ^ 3 * v := by
    apply hjoint.trans
    calc
      _ ≤ c * (κ ^ 3 / 131072) := mul_le_mul_of_nonneg_left hreturn (by dsimp [c]; positivity)
      _ ≤ (524288 * v) * (κ ^ 3 / 131072) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have hsplit : P.real (H ∩ F) + P.real (F \ H) = P.real F := by
    rw [inter_comm]
    exact measureReal_inter_add_sdiff hHm
  have heq : F \ H = {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w ∧
      ∀ n : ℕ, n ≤ N → (fun i ↦ B i n ω) ∉ coordinateCube z r} := by
    ext ω
    simp [F, H]
  rw [← heq]
  calc
    _ = 4 * κ ^ 3 * v := by dsimp [v]; ring
    _ ≤ _ := by linarith

/-- The original one-standard-deviation specialization, with its original
explicit constants and unchanged assumptions. -/
theorem brownian_three_cube_avoiding_endpoint_lower
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (z q : Fin 3 → ℝ) {r w D : ℝ} (hr : 4 ≤ r) (hw : 0 < w)
    (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor (1 / 67108864) * r ≤ |z 0|)
    (hfar : D ≤ |q 0 - z 0|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |q i| + w ≤ Real.sqrt (N : ℝ)) :
    (w / Real.sqrt (N : ℝ)) ^ 3 / 128 ≤
      P.real {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w ∧
        ∀ n : ℕ, n ≤ N → (fun i ↦ B i n ω) ∉ coordinateCube z r} := by
  have h := brownian_three_cube_avoiding_endpoint_lower_of_density hB hBm
    (M := 1) (κ := 1 / 8) (by norm_num) (by norm_num)
    (by rw [gaussianBoxDensityFloor_one]; exact gaussianUnitDensityFloor_ge_eighth)
    z q hr hw hrw hD (by norm_num; exact hremote) hfar hsmall hN hsep
    (by simpa only [one_mul] using hnear)
  convert h using 1
  ring

end Capacity
