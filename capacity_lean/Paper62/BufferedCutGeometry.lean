import Paper62.EscapeDiscovery
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Transfer of the moving buffers at the two deterministic cuts on page 20. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
namespace Capacity.Paper62

theorem ordinary_steps_positive {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {cfg : Ω → Configuration d} (hp : UnitPoissonCountLaw μ cfg) (hd : 0 < d) (x : Space d) :
    ∀ᵐ v ∂poissonGreedyLaw μ cfg x, ∀ j : ℕ, 0 < dist (v j) (v (j+1)) := by
  apply (ae_map_iff (hp.greedyPath_aemeasurable x) ?_).mpr
  · filter_upwards [hp.ae_infinite hd] with w hw j
    exact dist_pos.mpr (greedyPath_step_ne (cfg w).2 hw x j).symm
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const ((measurable_pi_apply j).dist (measurable_pi_apply (j+1)))

private theorem buffered_point_transfer {d : ℕ} {a b : Space d} {S : Set (Space d)} {e : ℝ}
    (he : 0 ≤ e) (h : dist a b ≤ e) (clear : a ∉ cthickening (5+e) S) : b ∉ cthickening 5 S := by
  intro hit
  apply clear
  rw [add_comm]
  exact cthickening_cthickening_subset he (by norm_num) S (mem_cthickening_of_dist_le a b e _ hit h)

private theorem buffered_ball_transfer {d : ℕ} {a b a' b' : Space d} {D : Set (Space d)} {e : ℝ}
    (he : 0 < e) (h₀ : dist a a' ≤ e) (h₁ : dist b b' ≤ e) (step : 0 < dist a b)
    (clear : ∀ w ∈ ball a (dist a b), w ∉ cthickening (5+3*e) Dᶜ) :
    ball a' (dist a' b') ⊆ D ∩ (cthickening 5 Dᶜ)ᶜ := by
  intro w hw
  have rad := dist_triangle4 a' a b b'
  have within : w ∈ thickening (3*e) (ball a (dist a b)) := by
    rw [_root_.thickening_ball (by positivity) step,mem_ball]
    have tri := dist_triangle w a' a
    rw [dist_comm a' a] at rad tri
    linarith only [mem_ball.mp hw,rad,tri,h₀,h₁]
  obtain ⟨z,hz,near⟩ := mem_thickening_iff.mp within
  have far := buffered_point_transfer (by positivity : 0 ≤ 3*e) ((dist_comm z w).le.trans near.le) (clear z hz)
  exact ⟨by by_contra out; exact far (self_subset_cthickening _ out),far⟩

/-- The initial seed is in the empty ball. Subsequent restrictions are indexed
by the seed's absolute time, even when the two cuts have different lengths. -/
theorem buffered_cut_geometry {d : ℕ} {D U Q A : Set (Space d)} (V Z : Path d) (t b m H : ℕ)
    (bm : b < m) (bH : b < H/2) (e : ℕ → ℝ) (ep : ∀ j, 0 < e j) (mono : Monotone e)
    {y : Space d} {s : ℝ} (emptyBall : ∀ a ∈ A, s ≤ dist y a)
    (entrance : ∀ k < b, Z (k+1) ∈ ball y (s-6) ∧
      ball (Z k) (dist (Z k) (Z (k+1))) ⊆ D ∩ (cthickening 5 Dᶜ)ᶜ)
    (close : ∀ j ≤ H-b, dist (V (t+j)) (Z (b+j)) ≤ e j)
    (positive : ∀ k, 0 < dist (V k) (V (k+1)))
    (route : ∀ j : ℕ, 0 < j → j ≤ H-b →
      V (t+j) ∉ cthickening (5+e j) A ∧
      (∀ w ∈ ball (V (t+(j-1))) (dist (V (t+(j-1))) (V (t+j))), w ∉ cthickening (5+3*e j) Dᶜ) ∧
      (m ≤ b+j → V (t+j) ∉ cthickening (5+e j) Q) ∧
      (H/2 ≤ b+j → V (t+j) ∉ cthickening (5+e j) Uᶜ)) :
    Z ∈ bufferedEscapeEvent D U Q A m H := by
  refine ⟨?_,?_,?_⟩
  · intro k hk
    by_cases before : k < b
    · obtain ⟨inside,domain⟩ := entrance k before
      refine ⟨?_,domain⟩
      intro bad
      obtain ⟨a,ha,near⟩ := mem_thickening_iff.mp (cthickening_subset_thickening' (by norm_num : (0:ℝ) < 6) (by norm_num : (5:ℝ)<6) A bad)
      have tri := dist_triangle y (Z (k+1)) a
      rw [dist_comm y (Z (k+1))] at tri
      linarith only [tri,emptyBall a ha,mem_ball.mp inside,near]
    · let j := k-b
      have eq : b+j=k := by dsimp [j]; omega
      have last : j+1 ≤ H-b := by omega
      have h := route (j+1) (by omega) last
      have h₀ := (close j (by omega)).trans (mono (Nat.le_succ j))
      have h₁ := close (j+1) last
      rw [show b+(j+1)=k+1 by omega] at h₁
      rw [eq] at h₀
      have step : 0 < dist (V (t+j)) (V (t+(j+1))) := by simpa only [Nat.add_assoc] using positive (t+j)
      exact ⟨buffered_point_transfer (ep _).le h₁ h.1,buffered_ball_transfer (ep _) h₀ h₁ step (by simpa only [Nat.add_sub_cancel] using h.2.1)⟩
  · intro k hk
    let j := k-b
    have eq : b+j=k := by dsimp [j]; have := hk.1; omega
    have h := route j (by have := hk.1; omega) (by have := hk.2; omega)
    have dist := close j (by have := hk.2; omega)
    rw [eq] at dist
    exact buffered_point_transfer (ep _).le dist (h.2.2.1 (eq ▸ hk.1))
  · intro k hk
    let j := k-b
    have eq : b+j=k := by dsimp [j]; have := hk.1; omega
    have h := route j (by have := hk.1; omega) (by have := hk.2; omega)
    have dist := close j (by have := hk.2; omega)
    rw [eq] at dist
    have far := buffered_point_transfer (ep _).le dist (h.2.2.2 (eq ▸ hk.1))
    exact ⟨by by_contra out; exact far (self_subset_cthickening _ out),far⟩

end Capacity.Paper62
