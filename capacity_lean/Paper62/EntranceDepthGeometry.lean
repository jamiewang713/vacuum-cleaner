import Paper62.BufferedLastCutEvents

/-! Clearance from the boundary and the endpoint conditions for the entrance on pages 21–22. -/
noncomputable section
open Metric Set
namespace Capacity.Paper62

/-- Squared distance to the centre in coordinates based at the nearest point of the history. -/
theorem entrance_distance_sq {d : ℕ} {e : Space d} (unit : ‖e‖ = 1) (x : Space d) (s : ℝ) :
    dist x (s • e)^2 = s^2 - 2*s*inner ℝ e x + ‖x‖^2 := by
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    unit,mul_one,sq_abs,real_inner_comm x e]
  ring

/-- Removing the component parallel to a unit inward normal contracts the norm. -/
theorem entrance_transverse_le {d : ℕ} {e : Space d} (unit : ‖e‖ = 1) (x : Space d) :
    ‖x - (inner ℝ e x) • e‖ ≤ ‖x‖ := by
  have eq := norm_sub_sq_real x ((inner ℝ e x) • e)
  rw [real_inner_smul_right,real_inner_comm e x,norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs] at eq
  nlinarith only [eq,sq_nonneg (inner ℝ e x),norm_nonneg x,
    norm_nonneg (x-(inner ℝ e x) • e)]

/-- Clearance during initialization, including every positive-time landing with height at least ten. -/
theorem entrance_initial_clearance {d : ℕ} {e x : Space d} (unit : ‖e‖=1) {s : ℝ}
    (radius : 10 ≤ s) (height : 10 ≤ inner ℝ e x) (spread : ‖x‖^2 ≤ 8*s) :
    dist x (s • e) < s-6 := by
  have eq := entrance_distance_sq unit x s
  nlinarith only [eq,spread,mul_le_mul_of_nonneg_left height (by linarith only [radius] : 0 ≤ s),
    radius,dist_nonneg (x:=x) (y:=s • e),sq_nonneg (dist x (s • e)-(s-6))]

/-- One integer landing in the doubling segment. The last implication gives the next depth target. -/
theorem entrance_doubling_landing {d : ℕ} {e x v b : Space d} (unit : ‖e‖=1) {K a s : ℝ}
    (ap : 0 < a) (scale : 1 ≤ K*Real.sqrt d) (room : 100*(K*Real.sqrt d)^2*a ≤ s)
    (height : inner ℝ e x ∈ Icc a (1.1*a))
    (lateral : ‖x - (inner ℝ e x) • e‖ ≤ K*Real.sqrt d*a)
    (normal : inner ℝ e x + inner ℝ e b ∈ Icc (0.6*a) (2.8*a))
    (motion : ‖b‖ ≤ K/2*Real.sqrt d*a) (coupled : dist v b ≤ a/100) :
    dist (x+v) (s • e) ≤ s-a/4 ∧
      (inner ℝ e x + inner ℝ e b ∈ Icc (2.04*a) (2.16*a) →
        inner ℝ e (x+v) ∈ Icc (2*a) (1.1*(2*a)) ∧
        ‖(x+v) - (inner ℝ e (x+v)) • e‖ ≤ K*Real.sqrt d*(2*a)) := by
  let k := K*Real.sqrt d
  have ka : a ≤ k*a := le_mul_of_one_le_left ap.le scale
  have len : ‖v‖ ≤ k*a/2+a/100 := by
    have h := dist_triangle v b 0
    simp only [dist_zero_right] at h
    dsimp only [k]; linarith only [h,motion,coupled]
  have err := abs_real_inner_le_norm e (v-b)
  rw [unit,one_mul,inner_sub_right,← dist_eq_norm] at err
  obtain ⟨lo,hi⟩ := abs_le.mp (err.trans coupled)
  have depth : a/2 ≤ inner ℝ e (x+v) := by
    rw [inner_add_right]; linarith only [lo,normal.1,ap]
  have xlen : ‖x‖ ≤ k*a+1.1*a := by
    have h := norm_add_le (x-(inner ℝ e x) • e) ((inner ℝ e x) • e)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ap.le.trans height.1),unit,mul_one] at h
    linarith only [h,lateral,height.2]
  have bound : ‖x+v‖ ≤ 3*k*a := by linarith only [norm_add_le x v,xlen,len,ka,ap]
  constructor
  · have ksq : 1 ≤ k^2 := one_le_pow₀ scale
    have rs : 100*a ≤ s := by
      linarith only [mul_le_mul_of_nonneg_right ksq ap.le,room]
    have sp : 0 ≤ s := by linarith only [rs,ap]
    have price := mul_le_mul_of_nonneg_right room ap.le
    have normsq := pow_le_pow_left₀ (norm_nonneg _) bound 2
    have eq := entrance_distance_sq unit (x+v) s
    change 100*k^2*a*a ≤ s*a at price
    nlinarith only [eq,normsq,price,mul_le_mul_of_nonneg_left depth sp,rs,ap,
      sq_nonneg a,sq_nonneg (dist (x+v) (s • e)-(s-a/4)),dist_nonneg (x:=x+v) (y:=s • e)]
  · intro finish
    rw [inner_add_right]
    constructor
    · constructor <;> linarith only [lo,hi,finish.1,finish.2,ap]
    · rw [add_smul,show x+v-((inner ℝ e x) • e + (inner ℝ e v) • e) =
          (x-(inner ℝ e x) • e)+(v-(inner ℝ e v) • e) by abel]
      have h := (norm_add_le _ _).trans (add_le_add lateral (entrance_transverse_le unit v))
      change _ ≤ k*(2*a)
      change _ ≤ k*a+‖v‖ at h
      linarith only [h,len,ka,ap]

/-- A coupled terminal segment stays in the empty ball, and its last landing is in the inner third. -/
theorem entrance_terminal_landing {d : ℕ} {x y w : Space d} {a s t : ℝ} (scale : 100 ≤ a)
    (radius : a ≤ s) (clear : dist x y ≤ s-a/4) (time : t ∈ Icc (0:ℝ) 1)
    (tube : dist w ((1-t) • x + t • y) ≤ a/8) :
    w ∈ ball y (s-6) ∧ (t=1 → w ∈ ball y (s/3)) := by
  have conv : dist ((1-t) • x + t • y) y = (1-t)*dist x y := by
    rw [dist_eq_norm,show (1-t) • x+t • y-y=(1-t) • (x-y) by module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr time.2),dist_eq_norm]
  have sum := dist_triangle w ((1-t) • x+t • y) y
  rw [conv] at sum
  refine ⟨?_,?_⟩
  · change dist w y < s-6
    linarith only [sum,tube,clear,scale,mul_le_of_le_one_left (dist_nonneg (x:=x) (y:=y))
      (by linarith only [time.1] : 1-t ≤ 1)]
  · rintro rfl
    simp only [sub_self,zero_mul,add_zero] at sum
    change dist w y < s/3
    linarith only [sum,tube,scale,radius]

/-- Integer endpoint control gives the open search-ball condition in the entrance test as well. -/
theorem bufferedSeedEntrance_of_landings {d b : ℕ} {D : Set (Space d)} {y : Space d} {s : ℝ} {Z : Path d}
    (start : dist (Z 0) y < s+1) (land : ∀ k < b, Z (k+1) ∈ ball y (s-6))
    (finish : Z b ∈ ball y (s/3)) (room : ball y (3*s+4) ⊆ D ∩ (cthickening 5 Dᶜ)ᶜ) :
    Z ∈ bufferedSeedEntrance D y s b := by
  refine ⟨finish,fun k hk => ⟨land k hk,?_⟩⟩
  have prev : dist (Z k) y < s+1 := by
    cases k with
    | zero => exact start
    | succ k => have h := land k (by omega); change dist (Z (k+1)) y < s-6 at h; linarith
  have next := land k hk
  change dist (Z (k+1)) y < s-6 at next
  intro w hw
  apply room
  change dist w y < 3*s+4
  change dist w (Z k) < dist (Z k) (Z (k+1)) at hw
  have jump := dist_triangle (Z k) y (Z (k+1))
  rw [dist_comm y (Z (k+1))] at jump
  linarith only [prev,next,hw,jump,dist_triangle w (Z k) y]

end Capacity.Paper62

