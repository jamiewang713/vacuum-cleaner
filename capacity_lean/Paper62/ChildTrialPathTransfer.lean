import Paper62.ParentBrownianChildTrial
import Paper62.EscapeEvents

/-! Transfer the Brownian trial to a fresh path, with the comparison error
at the actual lag. Confinement controls the entire open ball of each search. -/
noncomputable section
open Set Metric
namespace Capacity.Paper62

theorem child_trial_path_transfer {d : ℕ} {ι : Type*} (S : Finset ι) (c : ι → Space d) (o w : Space d)
    (W V : Path d) (F : Set (Space d)) {R r C : ℝ} {b m H : ℕ}
    (rp : 0<R) (small : r≤R/1000) (ratio : R/(d:ℝ)≤R/25)
    (start : dist w o≤R+R/d) (bm : b≤m) (bh : b≤H/2)
    (burn : ∀ j≤b, dist (W j) w≤r/10) (compare : ∀ j∈Finset.Icc b H, dist (W j) (V j)≤C*(j:ℝ)^(0.48:ℝ))
    (scale : ∀ j≤H, C*(j:ℝ)^(0.48:ℝ)<R/d)
    (motion : ∀ j∈Finset.Icc b H, dist (V j) w<0.8*R)
    (inward : ∀ j∈Finset.Icc (H/2) H, dist (V j) o≤R-R/d)
    (avoid : ∀ i∈S, ∀ j∈Finset.Icc m H, 2*r+C*(j:ℝ)^(0.48:ℝ)<dist (V j) (c i))
    (history : ∀ j∈Finset.Icc 1 H, W j∉F ∩ ball w (0.95*R)) :
    W∈capacityEscapeEvent (ball o (4*R)) (ball o R) (⋃ i∈S,ball (c i) (2*r)) F m H := by
  have loc (j : ℕ) (hj : j≤H) : dist (W j) w<0.85*R := by
    by_cases soon : j≤b
    · linarith only [burn j soon,small,rp]
    · have idx := Finset.mem_Icc.mpr ⟨(le_of_not_ge soon),hj⟩
      linarith only [dist_triangle (W j) (V j) w,compare j idx,scale j hj,motion j idx,ratio,rp]
  refine ⟨?_,?_,?_⟩
  · intro k hk
    have cur := loc k hk.le
    have next := loc (k+1) (by omega)
    refine ⟨fun hit => history _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) ⟨hit,mem_ball.mpr (by linarith only [next,rp])⟩,?_⟩
    intro z hz
    have step := dist_triangle (W k) w (W (k+1))
    rw [dist_comm w (W (k+1))] at step
    apply mem_ball.mpr
    linarith only [dist_triangle z (W k) o,dist_triangle (W k) w o,mem_ball.mp hz,step,cur,next,start,ratio,rp]
  · intro j hj hit
    obtain ⟨i,hi,near⟩ := mem_iUnion₂.mp hit
    have idx := Finset.mem_Icc.mpr ⟨bm.trans hj.1,hj.2⟩
    have tri := dist_triangle (V j) (W j) (c i)
    rw [dist_comm (V j) (W j)] at tri
    linarith only [tri,mem_ball.mp near,avoid i hi j (Finset.mem_Icc.mpr hj),compare j idx]
  · intro j hj
    have idx := Finset.mem_Icc.mpr ⟨bh.trans hj.1,hj.2⟩
    apply mem_ball.mpr
    linarith only [dist_triangle (W j) (V j) o,compare j idx,scale j hj.2,inward j (Finset.mem_Icc.mpr hj)]

end Capacity.Paper62

