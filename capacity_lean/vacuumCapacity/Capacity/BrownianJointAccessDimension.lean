import Capacity.BrownianJointAccess
import Capacity.BrownianEuclideanMaximal

/-! Endpoint access in all coordinates while avoiding a local cube or ball.
The three-coordinate path event is independent of the remaining endpoint
coordinates, as derived from zero Gaussian cross-covariances. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace Capacity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private theorem brownian_cube_avoiding_endpoint_lower_add
    {m : ℕ} {B : Fin (3 + m) → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    {M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hκM : κ ≤ gaussianBoxDensityFloor M)
    (z q : Fin (3 + m) → ℝ) {r w D : ℝ} (hr : 4 ≤ r) (hw : 0 < w)
    (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor (κ ^ 3 / 131072) * r ≤ |z 0|)
    (hfar : D ≤ |q 0 - z 0|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |q i| + w ≤ M * Real.sqrt (N : ℝ)) :
    (2 * κ * w / Real.sqrt (N : ℝ)) ^ (3 + m) / 2 ≤
      P.real {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w ∧
        ∀ n : ℕ, n ≤ N → (fun i ↦ B i n ω) ∉ coordinateCube z r} := by
  have : IsProbabilityMeasure P := hB.gaussian.isProbabilityMeasure
  let f : Fin 3 → Fin (3 + m) := Fin.castAdd m
  let g : Fin m → Fin (3 + m) := Fin.natAdd 3
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg (fun k : Fin (3 + m) ↦ k.val) hij
    change i.val = j.val at he
    exact Fin.ext he
  have hg : Function.Injective g := by
    intro i j hij
    have he := congrArg (fun k : Fin (3 + m) ↦ k.val) hij
    change 3 + i.val = 3 + j.val at he
    exact Fin.ext (by omega)
  have hcross (i : Fin 3) (j : Fin m) : f i ≠ g j := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = 3 + j.val at hv
    omega
  let X : Ω → (Fin 3 × ℝ≥0 → ℝ) := fun ω a ↦ B (f a.1) a.2 ω
  let Y : Ω → (Fin m → ℝ) := fun ω i ↦ B (g i) N ω
  have hind : IndepFun X Y P := by
    let F : (Fin 3 × ℝ≥0) ⊕ Fin m → Fin (3 + m) × ℝ≥0 :=
      Sum.elim (fun a ↦ (f a.1, a.2)) (fun i ↦ (g i, N))
    have hG : IsGaussianProcess (Sum.elim
        (fun a : Fin 3 × ℝ≥0 ↦ B (f a.1) a.2) (fun i : Fin m ↦ B (g i) N)) P := by
      have hh := hB.gaussian.comp_right F
      have he : ((fun a : Fin (3 + m) × ℝ≥0 ↦ B a.1 a.2) ∘ F) =
          Sum.elim (fun a : Fin 3 × ℝ≥0 ↦ B (f a.1) a.2) (fun i : Fin m ↦ B (g i) N) := by
        funext a
        cases a <;> rfl
      rwa [he] at hh
    apply hG.indepFun_of_covariance_eq_zero
      (fun a ↦ (hBm (f a.1) a.2).aemeasurable)
      (fun i ↦ (hBm (g i) N).aemeasurable)
    intro a i
    simpa [hcross] using hB.covariance (f a.1) (g i) a.2 N
  let E : Set (Fin 3 × ℝ≥0 → ℝ) :=
    {v | (fun i ↦ v (i, N)) ∈ coordinateCube (q ∘ f) w ∧
      ∀ n : ℕ, n ≤ N → (fun i ↦ v (i, n)) ∉ coordinateCube (z ∘ f) r}
  have hEm : MeasurableSet E := by
    simp only [E, ofPred_and, ofPred_forall]
    apply MeasurableSet.inter
    · exact (measurable_pi_lambda _ (fun i ↦ measurable_pi_apply (i, (N : ℝ≥0))))
        (coordinateCube_measurable (q ∘ f) w)
    · apply MeasurableSet.iInter
      intro n
      apply MeasurableSet.iInter
      intro _
      have hc : MeasurableSet {v : Fin 3 × ℝ≥0 → ℝ |
          (fun i ↦ v (i, (n : ℝ≥0))) ∈ coordinateCube (z ∘ f) r} :=
        (measurable_pi_lambda _ (fun i ↦ measurable_pi_apply (i, (n : ℝ≥0))))
          (coordinateCube_measurable (z ∘ f) r)
      exact hc.compl
  have hprod : P.real (X ⁻¹' E ∩ Y ⁻¹' coordinateCube (q ∘ g) w) =
      P.real (X ⁻¹' E) * P.real (Y ⁻¹' coordinateCube (q ∘ g) w) := by
    rw [Measure.real, hind.measure_inter_preimage_eq_mul E (coordinateCube (q ∘ g) w)
      hEm (coordinateCube_measurable (q ∘ g) w), ENNReal.toReal_mul]
    rfl
  have hfirst : (2 * κ * w / Real.sqrt (N : ℝ)) ^ 3 / 2 ≤ P.real (X ⁻¹' E) := by
    exact brownian_three_cube_avoiding_endpoint_lower_of_density (hB.reindex f hf)
      (fun i t ↦ hBm (f i) t) hM hκ hκM
      (z ∘ f) (q ∘ f) hr hw hrw hD hremote hfar hsmall hN hsep (fun i ↦ hnear (f i))
  have htail : (2 * κ * w / Real.sqrt (N : ℝ)) ^ m ≤
      P.real (Y ⁻¹' coordinateCube (q ∘ g) w) :=
    brownian_cube_endpoint_density_lower_of_radius (t := (N : ℝ≥0))
      (hB.reindex g hg) (by exact_mod_cast hN) hM hκ hκM (q ∘ g) hw (fun i ↦ hnear (g i))
  have hsub : X ⁻¹' E ∩ Y ⁻¹' coordinateCube (q ∘ g) w ⊆
      {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w ∧
        ∀ n : ℕ, n ≤ N → (fun i ↦ B i n ω) ∉ coordinateCube z r} := by
    intro ω hω
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · exact hω.1.1 j
      · exact hω.2 j
    · intro n hn hc
      exact hω.1.2 n hn (fun i ↦ hc (f i))
  calc
    _ = ((2 * κ * w / Real.sqrt (N : ℝ)) ^ 3 / 2) *
        (2 * κ * w / Real.sqrt (N : ℝ)) ^ m := by
      rw [pow_add]
      ring
    _ ≤ P.real (X ⁻¹' E) * P.real (Y ⁻¹' coordinateCube (q ∘ g) w) :=
      mul_le_mul hfirst htail (by positivity) measureReal_nonneg
    _ = P.real (X ⁻¹' E ∩ Y ⁻¹' coordinateCube (q ∘ g) w) := hprod.symm
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)

theorem brownian_cube_avoiding_endpoint_lower_of_density
    {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} (hd : 3 ≤ d)
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    {M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hκM : κ ≤ gaussianBoxDensityFloor M)
    (z q : Fin d → ℝ) {r w D : ℝ} (hr : 4 ≤ r) (hw : 0 < w)
    (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor (κ ^ 3 / 131072) * r ≤ |z ⟨0, by omega⟩|)
    (hfar : D ≤ |q ⟨0, by omega⟩ - z ⟨0, by omega⟩|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |q i| + w ≤ M * Real.sqrt (N : ℝ)) :
    (2 * κ * w / Real.sqrt (N : ℝ)) ^ d / 2 ≤
      P.real {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w ∧
        ∀ n : ℕ, n ≤ N → (fun i ↦ B i n ω) ∉ coordinateCube z r} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact brownian_cube_avoiding_endpoint_lower_add hB hBm hM hκ hκM z q hr hw hrw hD
    hremote hfar hsmall hN hsep hnear

theorem euclidean_brownian_ball_avoiding_endpoint_lower_of_density
    {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 3 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (hVm : ∀ t, Measurable (V t))
    {M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hκM : κ ≤ gaussianBoxDensityFloor M)
    (z q : EuclideanSpace ℝ (Fin d)) {r w D : ℝ} (hr : 4 ≤ r) (hw : 0 < w)
    (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor (κ ^ 3 / 131072) * r ≤ |z ⟨0, by omega⟩|)
    (hfar : D ≤ |q ⟨0, by omega⟩ - z ⟨0, by omega⟩|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |q i| + w ≤ M * Real.sqrt (N : ℝ)) :
    (2 * κ * w / Real.sqrt (N : ℝ)) ^ d / 2 ≤
      P.real {ω | (∀ i, |V N ω i - q i| ≤ w) ∧
        ∀ n : ℕ, n ≤ N → r < ‖V n ω - z‖} := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hB := brownian_family_of_euclidean hG hmean hcov hcont
  have hBm i t : Measurable (fun ω ↦ V t ω i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp (hVm t)
  have h := brownian_cube_avoiding_endpoint_lower_of_density hd hB hBm hM hκ hκM
    (fun i ↦ z i) (fun i ↦ q i)
    hr hw hrw hD hremote hfar hsmall hN hsep hnear
  apply h.trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  intro ω hω
  refine ⟨hω.1, fun n hn ↦ lt_of_not_ge (fun hc ↦ ?_)⟩
  apply hω.2 n hn
  intro i
  exact (PiLp.norm_apply_le (V n ω - z) i).trans hc

theorem brownian_cube_avoiding_endpoint_lower
    {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} (hd : 3 ≤ d)
    (hB : IsBrownianFamily B P) (hBm : ∀ i t, Measurable (B i t))
    (z q : Fin d → ℝ) {r w D : ℝ} (hr : 4 ≤ r) (hw : 0 < w)
    (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor (1 / 67108864) * r ≤ |z ⟨0, by omega⟩|)
    (hfar : D ≤ |q ⟨0, by omega⟩ - z ⟨0, by omega⟩|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |q i| + w ≤ Real.sqrt (N : ℝ)) :
    (w / (4 * Real.sqrt (N : ℝ))) ^ d / 2 ≤
      P.real {ω | (fun i ↦ B i N ω) ∈ coordinateCube q w ∧
        ∀ n : ℕ, n ≤ N → (fun i ↦ B i n ω) ∉ coordinateCube z r} := by
  have h := brownian_cube_avoiding_endpoint_lower_of_density hd hB hBm
    (M := 1) (κ := 1 / 8) (by norm_num) (by norm_num)
    (by rw [gaussianBoxDensityFloor_one]; exact gaussianUnitDensityFloor_ge_eighth)
    z q hr hw hrw hD (by norm_num; exact hremote) hfar hsmall hN hsep
    (by simpa only [one_mul] using hnear)
  convert h using 1
  congr 2
  ring

theorem euclidean_brownian_ball_avoiding_endpoint_lower
    {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hd : 3 ≤ d)
    (hG : IsGaussianProcess V P) (hmean : ∀ t, (∫ ω, V t ω ∂P) = 0)
    (hcov : ∀ i j s t, cov[fun ω ↦ V s ω i, fun ω ↦ V t ω j; P] =
      if i = j then (min s t : ℝ≥0) else 0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω))
    (hVm : ∀ t, Measurable (V t))
    (z q : EuclideanSpace ℝ (Fin d)) {r w D : ℝ} (hr : 4 ≤ r) (hw : 0 < w)
    (hrw : r ≤ w) (hD : 0 < D)
    (hremote : brownianRemoteFactor (1 / 67108864) * r ≤ |z ⟨0, by omega⟩|)
    (hfar : D ≤ |q ⟨0, by omega⟩ - z ⟨0, by omega⟩|) (hsmall : 2 * (w + r) ≤ D)
    {N : ℕ} (hN : 0 < N) (hsep : Real.sqrt (N : ℝ) ≤ 4 * D)
    (hnear : ∀ i, |q i| + w ≤ Real.sqrt (N : ℝ)) :
    (w / (4 * Real.sqrt (N : ℝ))) ^ d / 2 ≤
      P.real {ω | (∀ i, |V N ω i - q i| ≤ w) ∧
        ∀ n : ℕ, n ≤ N → r < ‖V n ω - z‖} := by
  have h := euclidean_brownian_ball_avoiding_endpoint_lower_of_density hd hG hmean hcov hcont hVm
    (M := 1) (κ := 1 / 8) (by norm_num) (by norm_num)
    (by rw [gaussianBoxDensityFloor_one]; exact gaussianUnitDensityFloor_ge_eighth)
    z q hr hw hrw hD (by norm_num; exact hremote) hfar hsmall hN hsep
    (by simpa only [one_mul] using hnear)
  convert h using 1
  congr 2
  ring

end Capacity
