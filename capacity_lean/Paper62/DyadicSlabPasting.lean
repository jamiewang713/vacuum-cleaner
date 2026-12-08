import Paper62.SlabCoupling
import Paper62.SlabPasting

/-! The same proposal stream and Brownian trajectory for all the slabs of
a finite dyadic horizon. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace Capacity.Paper62

def dyadicSlabCut : ℕ → ℕ
  | 0 => 0
  | i+1 => 2^i

theorem dyadicSlabCut_next (i : ℕ) : dyadicSlabCut i+2^(i-1) = dyadicSlabCut (i+1) := by
  cases i <;> simp [dyadicSlabCut,pow_succ,Nat.mul_two]

theorem dyadicSlabCut_mono : Monotone dyadicSlabCut := monotone_nat_of_le_succ
  (fun i => (Nat.le_add_right (dyadicSlabCut i) _).trans_eq (dyadicSlabCut_next i))

private theorem join_prefix_tail {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {cfg : Ω → Configuration d} (hc : Measurable cfg)
    (s n : ℕ) (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p) (hlog : 2*Real.log (2*n) ≤ p)
    (hb : ∀ j ≤ n, eLpNorm (intervalJoin cfg 0 s j) (.ofReal p) (Measure.infinitePi (fun _ : ℕ => μ)) ≤
      .ofReal (36*unitVolumeRadius d*p)) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {w | ∃ j ≤ n, 72*Real.exp 1*p <
      ‖(unitVolumeRadius d)⁻¹ • intervalJoin cfg 0 s j w‖} ≤ .ofReal (Real.exp (-p)) := by
  let a := unitVolumeRadius d
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let J := intervalJoin cfg 0 s
  have hm (l j : ℕ) : Measurable (intervalEndpoint cfg l j) :=
    (measurable_pi_apply _).comp (measurable_intervalPath hc _)
  have mJ (j) : Measurable (J j) := ((hm 0 (s+j)).sub (hm 0 s)).sub (hm _ j)
  let F (w : ℕ → Ω) := (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun j => ‖J j w‖)
  have mF : Measurable F := by
    have h := Finset.measurable_sup' (s := Finset.range (n+1)) Finset.nonempty_range_add_one
      (f := fun j w => ‖J j w‖) (fun j _ => (mJ j).norm)
    simpa only [F,Finset.sup'_apply] using (show Measurable (fun w => ((Finset.range (n+1)).sup'
      Finset.nonempty_range_add_one (fun j w => ‖J j w‖)) w) from h)
  have hp' : 0 < p := by linarith
  have ha : 0 < a := unitVolumeRadius_pos _
  have hf := finite_maximum_Lp (Finset.range (n+1)) Finset.nonempty_range_add_one J
    (fun j _ => mJ j) (by positivity : 0 ≤ 36*a*p) hp' (fun j hj => hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hbnd : eLpNorm F (.ofReal p) P ≤ .ofReal (72*a*p) := by
    apply hf.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.card_range]
    linarith only [mul_le_mul_of_nonneg_left (finite_maximum_factor hn (by omega : n+1 ≤ 2*n) hp' hlog)
      (by positivity : 0 ≤ 36*a*p)]
  apply (measure_mono ?_).trans (exp_tail_of_Lp mF.aestronglyMeasurable hp' (by positivity) hbnd)
  rintro w ⟨j,hj,hbad⟩
  have hsup : ‖J j w‖ ≤ F w := Finset.le_sup' (fun j => ‖J j w‖) (Finset.mem_range.mpr (by omega : j < n+1))
  change 72*Real.exp 1*p < ‖a⁻¹ • J j w‖ at hbad
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),mul_comm a⁻¹,← div_eq_mul_inv,lt_div_iff₀ ha] at hbad
  change Real.exp 1*(72*a*p) < ‖F w‖
  linarith only [hbad,hsup,Real.le_norm_self (F w)]

/-- One coupling through 2^L. At each slab the estimate compares the
increments of the full walk and the pasted Brownian path, including the
cost of joining the slab to the entire preceding history. -/
theorem dyadic_pasted_increment_tails.{u,v} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h₁ : ℝ, 0 < h₁ → h₁ ≤ h₀ →
      ∀ α : ℝ, 0 < α → 20*α < h₁ → ∀ᶠ d : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {cfg : Ω → Configuration d}
      (hp : UnitPoissonCountLaw μ cfg) {Ξ : Type v} [MeasurableSpace Ξ]
      {P : Measure Ξ} {B : ℝ≥0 → Ξ → Space d}, StandardBrownianMotion B P →
      letI := hp.completion.isProbabilityMeasure
      let cfg' : NullMeasurableSpace Ω μ → Configuration d := cfg
      let ν := Measure.infinitePi (fun _ : ℕ => μ.completion)
      let a := unitVolumeRadius d
      let N := baseHorizon α d
      ∀ L : ℕ, 2^L ≤ N →
      let γ := normalizedDiffusion (poissonGreedyLaw μ cfg 0) (2^L)
      ∃ M : Measure ((ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d),
        IsProbabilityMeasure M ∧ HasLaw Prod.fst ν M ∧ StandardBrownianMotion (fun t z => z.2 t) M ∧
        ∀ i ≤ L, let s := dyadicSlabCut i
        let m : ℕ := 2^(i-1)
        ∀ p : ℝ, 2 ≤ p → 2*Real.log (2*m) ≤ p → 2*p ≤ 100*Real.log (4*N)^2 →
          M {z | ∃ j ≤ m, 2000000000*(m : ℝ)^(1/3 : ℝ)*p^3 <
            ‖a⁻¹ • (intervalEndpoint cfg' 0 (s+j) z.1-intervalEndpoint cfg' 0 s z.1) -
              γ • ((Real.sqrt d)⁻¹ • (z.2 (s+j : ℕ)-z.2 (s : ℕ)))‖} ≤ 6*ENNReal.ofReal (Real.exp (-p)) := by
  obtain ⟨hA,hAp,A⟩ := dyadic_slab_coupling_through_base.{u,v}
  obtain ⟨hJ,hJp,J⟩ := ordinary_join_Lp_through_base.{u}
  refine ⟨min hA hJ,lt_min hAp hJp,?_⟩
  intro h₁ h₁p hh α hα hs
  filter_upwards [A h₁ h₁p (hh.trans (min_le_left ..)) α hα hs,
    J h₁ h₁p (hh.trans (min_le_right ..)) α hα hs] with d hslab hjoin
  intro Ω _ μ cfg hp Ξ _ P B hB
  let := hp.completion.isProbabilityMeasure
  intro cfg' ν a N L hLN γ
  let S := (ℕ → NullMeasurableSpace Ω μ) × BrownianTrajectory d
  let I := Fin (L+1)
  have hf (i : I) := hslab hp hB (dyadicSlabCut i) (i.val-1) L (by have := i.isLt; omega) hLN
  choose M hM hν hBM htail using hf
  let _ (i : I) : IsProbabilityMeasure (M i) := hM i
  let A := Measure.pi M
  let cut (i : ℕ) := (dyadicSlabCut i : ℝ≥0)
  have hc : Monotone cut := fun i j h => by
    dsimp only [cut]
    exact_mod_cast dyadicSlabCut_mono h
  let X := selectedSlabStream (d := d) (Ω := NullMeasurableSpace Ω μ) (slabOwner L dyadicSlabCut)
  let F := pastedSlabBrownian (Ω := NullMeasurableSpace Ω μ) (d := d) (K := L) cut
  have mX : MeasurePreserving X A ν := selected_slab_stream_law μ.completion M hν _
  have hF : StandardBrownianMotion (fun t z => F z t) A := pasted_slab_brownian_law M hBM cut hc (by simp [cut,dyadicSlabCut])
  have mF : Measurable F := measurable_trajectory hF.measurable
  let π (z : I → S) := (X z,F z)
  have mπ : Measurable π := mX.measurable.prodMk mF
  let A' := A.map π
  have hF' : HasLaw (Prod.snd : S → _) (A.map F) A' := ⟨measurable_snd.aemeasurable,Measure.map_map measurable_snd mπ⟩
  refine ⟨A',Measure.isProbabilityMeasure_map mπ.aemeasurable,⟨measurable_fst.aemeasurable,?_⟩,
    (standardBrownian_trajectory_law hF (fun z => (F z).continuous)).pullback measurable_snd hF',?_⟩
  · exact (Measure.map_map measurable_fst mπ).trans mX.map_eq
  intro j hj s m p hp₂ hlog hup
  let i : I := ⟨j,by omega⟩
  let f (l n : ℕ) := intervalEndpoint cfg' l n
  have hcfg : Measurable cfg' := hp.configuration_measurable_completion
  have mf (l n) : Measurable (f l n) := (measurable_pi_apply n).comp (measurable_intervalPath hcfg l)
  have hlength : s+m = dyadicSlabCut (j+1) := dyadicSlabCut_next j
  have hmN : s+m ≤ N := hlength ▸ (dyadicSlabCut_mono (Nat.succ_le_succ hj)).trans hLN
  have hm : 1 ≤ m := Nat.one_le_two_pow
  let E := {w | ∃ r ≤ m, 72*Real.exp 1*p < ‖a⁻¹ • intervalJoin cfg' 0 s r w‖}
  let R := 1000000000*(m : ℝ)^(1/3 : ℝ)*p^3
  let C := {z : S | ∃ r ≤ m, R < ‖a⁻¹ • f s r z.1-γ • ((Real.sqrt d)⁻¹ • z.2 r)‖}
  let ε := ENNReal.ofReal (Real.exp (-p))
  have hE : A (X ⁻¹' E) ≤ ε := (Measure.le_map_apply mX.measurable.aemeasurable E).trans (by
    rw [mX.map_eq]
    exact join_prefix_tail hcfg s m hm hp₂ hlog (fun r hr =>
      hjoin hp.completion hcfg 0 s r (by omega) p hp₂ (by linarith only [hp₂,hup])))
  have hC : A ((fun z => z i) ⁻¹' C) ≤ 5*ε := calc
    _ ≤ A.map (fun z => z i) C := Measure.le_map_apply (μ := A) (f := fun z : I → S => z i)
      (measurable_pi_apply (X := fun _ : I => S) i).aemeasurable C
    _ = M i C := congrArg (fun θ : Measure S => θ C) (measurePreserving_eval M i).map_eq
    _ ≤ _ := htail i p hp₂ hlog hup
  let bad := {z : S | ∃ r ≤ m, 2000000000*(m : ℝ)^(1/3 : ℝ)*p^3 <
    ‖a⁻¹ • (f 0 (s+r) z.1-f 0 s z.1)-γ • ((Real.sqrt d)⁻¹ • (z.2 (s+r : ℕ)-z.2 s))‖}
  have mb : MeasurableSet bad := by
    have he : bad = ⋃ r : ℕ, ⋃ (_ : r ≤ m), {z | 2000000000*(m : ℝ)^(1/3 : ℝ)*p^3 <
        ‖a⁻¹ • (f 0 (s+r) z.1-f 0 s z.1)-γ • ((Real.sqrt d)⁻¹ • (z.2 (s+r : ℕ)-z.2 s))‖} := by ext z; simp [bad]
    rw [he]
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ?_
    have m₁ : Measurable (fun z : S => a⁻¹ • (f 0 (s+r) z.1-f 0 s z.1)) :=
      (((mf 0 (s+r)).sub (mf 0 s)).comp measurable_fst).const_smul a⁻¹
    have m₂ : Measurable (fun z : S => γ • ((Real.sqrt d)⁻¹ • (z.2 (s+r : ℕ)-z.2 s))) :=
      (((((measurable_trajectory_eval (s+r : ℕ)).sub (measurable_trajectory_eval s)).comp measurable_snd).const_smul
        (Real.sqrt d)⁻¹).const_smul γ)
    exact (m₁.sub m₂).norm
  change A.map π bad ≤ 6*ε
  rw [Measure.map_apply mπ mb]
  apply (measure_mono_ae (t := X ⁻¹' E ∪ (fun z => z i) ⁻¹' C) ?_).trans
    (((measure_union_le _ _).trans (add_le_add hE hC)).trans_eq (by ring))
  have hz := (measurePreserving_eval M i).quasiMeasurePreserving.ae (hBM i).zero_ae
  filter_upwards [hz] with z hz
  rintro ⟨r,hr,hbad⟩
  by_contra hn
  have hw : ‖a⁻¹ • intervalJoin cfg' 0 s r (X z)‖ ≤ 72*Real.exp 1*p :=
    le_of_not_gt (fun h => hn (Or.inl ⟨r,hr,h⟩))
  have hsl : ‖a⁻¹ • f s r (z i).1-γ • ((Real.sqrt d)⁻¹ • (z i).2 r)‖ ≤ R :=
    le_of_not_gt (fun h => hn (Or.inr ⟨r,hr,h⟩))
  have he : f s r (X z) = f s r (z i).1 := pasted_slab_endpoint cfg' dyadicSlabCut_mono i r
    (fun _ => (Nat.add_le_add_left hr s).trans_eq hlength) z
  have hinc := pasted_slab_increment hc i (r := (r : ℝ≥0)) (fun _ => by
    change (s : ℝ≥0)+r ≤ (dyadicSlabCut (j+1) : ℝ≥0)
    exact_mod_cast ((Nat.add_le_add_left hr s).trans_eq hlength : s+r ≤ dyadicSlabCut (j+1))) z
  change (z i).2 0 = 0 at hz
  rw [hz,sub_zero] at hinc
  have hinc' : F z (s+r : ℕ)-F z s = (z i).2 r := by rw [Nat.cast_add]; exact hinc
  change 2000000000*(m : ℝ)^(1/3 : ℝ)*p^3 <
    ‖a⁻¹ • (f 0 (s+r) (X z)-f 0 s (X z))-γ • ((Real.sqrt d)⁻¹ • (F z (s+r : ℕ)-F z s))‖ at hbad
  have htri := norm_add_le (a⁻¹ • intervalJoin cfg' 0 s r (X z))
    (a⁻¹ • f s r (z i).1-γ • ((Real.sqrt d)⁻¹ • (z i).2 r))
  have hsum : a⁻¹ • intervalJoin cfg' 0 s r (X z) + (a⁻¹ • f s r (z i).1-γ • ((Real.sqrt d)⁻¹ • (z i).2 r)) =
      a⁻¹ • (f 0 (s+r) (X z)-f 0 s (X z))-γ • ((Real.sqrt d)⁻¹ • (z i).2 r) := by
    rw [← he]
    simp only [intervalJoin,zero_add,f,smul_sub]
    abel
  rw [hinc'] at hbad
  rw [hsum] at htri
  have hp' : 1 ≤ p := by linarith
  have hmass : (1 : ℝ) ≤ (m : ℝ)^(1/3 : ℝ) := Real.one_le_rpow (Nat.one_le_cast.mpr hm) (by norm_num)
  have hscale : p ≤ (m : ℝ)^(1/3 : ℝ)*p^3 :=
    (by simpa using pow_le_pow_right₀ hp' (by decide : 1 ≤ 3) : p ≤ p^3) |>.trans
      (le_mul_of_one_le_left (by positivity) hmass)
  dsimp only [R] at hsl
  nlinarith only [hbad,htri,hw,hsl,hscale,hp₂,mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by linarith : 0 ≤ p)]

end Capacity.Paper62
