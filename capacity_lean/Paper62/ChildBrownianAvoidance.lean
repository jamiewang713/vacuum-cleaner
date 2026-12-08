import Paper62.ChildBrownianStartingCore
import Paper62.HeavyBallDyadicReturn

/-! Simultaneous avoidance of the enlarged doubled child cores in the
Brownian trial on page 25, including its growing comparison error. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical NNReal ENNReal
namespace Capacity.Paper62

theorem child_brownian_avoidance : ∀ᶠ d : ℕ in atTop,
    ∀ {Q : Measure (BrownianTrajectory d)}, StandardBrownianMotion (fun t (f : BrownianTrajectory d) => f t) Q →
    ∀ {ι : Type*} (S : Finset ι) (c : ι → Space d) (i₀ : ι) (v : Space d)
      {r B C σ : ℝ}, 0<r → 3≤B → 0<C → 0.1≤σ → dist v (c i₀)≤3*r →
      (∀ i∈S, i≠i₀ → r*B^2≤dist (c i₀) (c i)) →
      ∀ (b t : ℝ≥0), b≤t → 36*r^2≤(t:ℝ) →
      Q {f | ∃ i∈S, ∃ u : ℝ≥0, t≤u ∧ dist (v+σ • f u) (c i)≤2*r+C*((b+u:ℝ≥0):ℝ)^(0.48:ℝ)} ≤
        ENNReal.ofReal (((1/2:ℝ)^(d-2))+(S.card:ℝ)*(8/B^2)^(d-2)+
          (S.card:ℝ)*2*(80*C*(t:ℝ)^(-(1/50):ℝ))^(d-2)) := by
  filter_upwards [child_brownian_starting_core,eventually_ge_atTop 52] with d start hd
  intro Q hQ ι S c i₀ v r B C σ rp Bl cp diff near sep b t bt time
  let F (i : ι) := {f : BrownianTrajectory d | ∃ u : ℝ≥0, t≤u ∧ dist (v+σ • f u) (c i)≤4*r}
  let M (i : ι) := {f : BrownianTrajectory d | ∃ u : ℝ≥0, t≤u ∧ b≤u ∧ dist (v+σ • f u) (c i)≤(2*C)*((b+u:ℝ≥0):ℝ)^(0.48:ℝ)}
  have cover : {f : BrownianTrajectory d | ∃ i∈S, ∃ u : ℝ≥0, t≤u ∧ dist (v+σ • f u) (c i)≤2*r+C*((b+u:ℝ≥0):ℝ)^(0.48:ℝ)}
      ⊆ (F i₀ ∪ ⋃ i∈S.erase i₀,F i) ∪ ⋃ i∈S,M i := by
    rintro f ⟨i,hi,u,tu,hit⟩
    by_cases low : C*((b+u:ℝ≥0):ℝ)^(0.48:ℝ)≤2*r
    · have mem : f∈F i := ⟨u,tu,by linarith only [hit,low]⟩
      by_cases eq : i=i₀
      · exact Or.inl (Or.inl (eq ▸ mem))
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_erase.mpr ⟨eq,hi⟩,mem⟩))
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,u,tu,bt.trans tu,by linarith only [hit,not_le.mp low]⟩)
  have tp : 0<t := (show 0<36*r^2 by positivity).trans_le time
  have sp : 0<σ := by linarith only [diff]
  let D := (8/B^2)^(d-2)
  let E := 2*(80*C*(t:ℝ)^(-(1/50):ℝ))^(d-2)
  have Dp : 0≤D := by dsimp [D]; positivity
  have Ep : 0≤E := by dsimp [E]; positivity
  have fixed (i : ι) (hi : i∈S.erase i₀) : Q (F i)≤ENNReal.ofReal D := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    have far := sep i mem ne
    have tr := dist_triangle (c i₀) v (c i)
    rw [dist_comm (c i₀) v] at tr
    have large : 6*r≤r*B^2 := by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) Bl 2) rp.le,rp]
    have pos : 0<dist v (c i) := by linarith only [near,far,tr,large,rp]
    apply (brownian_remote_ball_hit hQ (by omega) v (c i) pos sp (show 0<4*r by positivity) |>.trans' (measure_mono ?_)).trans
    · apply ENNReal.ofReal_le_ofReal; apply pow_le_pow_left₀ (by positivity)
      apply (div_le_div_iff₀ pos (sq_pos_of_pos (by linarith only [Bl] : 0<B))).mpr
      nlinarith only [near,far,tr,large]
    · rintro f ⟨u,_,h⟩; exact ⟨u,h⟩
  have grow (i : ι) : Q (M i)≤ENNReal.ofReal E := by
    simpa only [show 40*(2*C)=80*C by ring] using heavy_ball_dyadic_return hQ hd v (c i) diff (by positivity : 0<2*C) b tp
  have Fsum := (measure_biUnion_finset_le (μ:=Q) (S.erase i₀) F).trans (Finset.sum_le_sum fixed)
  have Msum := (measure_biUnion_finset_le (μ:=Q) S M).trans (Finset.sum_le_sum (fun i _ => grow i))
  simp only [Finset.sum_const,nsmul_eq_mul] at Fsum Msum
  have costF : Q (⋃ i∈S.erase i₀,F i)≤(S.card:ℝ≥0∞)*ENNReal.ofReal D :=
    Fsum.trans (mul_le_mul_left (by exact_mod_cast Finset.card_le_card (S.erase_subset i₀)) _)
  have first := start hQ v (c i₀) rp diff t time
  apply (measure_mono cover).trans ((measure_union_le ..).trans (add_le_add ((measure_union_le ..).trans (add_le_add first costF)) Msum))
    |>.trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; dsimp only [D,E]; ring_nf; rfl

end Capacity.Paper62

