import Paper62.RetainedCubes
import Mathlib.Data.ZMod.Basic

/-! The finite mesh of child cores and its coordinate-residue colors in Section 7. -/
noncomputable section
open Set Metric
open scoped Classical
namespace Capacity.Paper62
variable {d : ℕ}

/-- Retain the mesh centers within one child radius of the attainable parent centers.
All their doubled cores are within the claimed trial-start radius. -/
theorem parent_child_mesh (hd : 25≤d) (o : Space d) {R r : ℝ} {N : ℕ} (rp : 0<r)
    (ratio : 1000*r≤R) (margin : 4*r*N+3*r≤R/d) :
    ∃ I : Finset (GridIndex d),
      (∀ x∈closedBall o (R+4*r*N), ∃ k∈I, x∈ball (bufferedCubeCenter r k) r) ∧
      (∀ k∈I, bufferedCubeCenter r k ∈ ball o (1.2*R) ∧ ball (bufferedCubeCenter r k) (4*r)⊆ball o (4*R) ∧
        ball (bufferedCubeCenter r k) (2*r)⊆closedBall o (R+R/d)) ∧
      (I.card:ℝ)≤(1+240*(R/r)*Real.sqrt d)^d := by
  let h := r/(100*Real.sqrt d)
  let S := R+4*r*N+r
  have dr : (25:ℝ)≤d := by exact_mod_cast hd
  have dp : 0<d := by omega
  have hp : 0<h := by dsimp only [h]; positivity
  have Rp : 0<R := by linarith only [rp,ratio]
  have rd := div_le_div_of_nonneg_left Rp.le (by norm_num : (0:ℝ)<25) dr
  have large : S≤1.2*R := by dsimp only [S]; linarith only [rd,margin,rp,Rp]
  let lo (i : Fin d) := ⌈(o i-S)/h⌉
  let hi (i : Fin d) := ⌊(o i+S)/h⌋
  let I := (Finset.Icc lo hi).filter fun k => dist (bufferedCubeCenter r k) o≤S
  refine ⟨I,?_,?_,?_⟩
  · intro x hx
    let k := bufferedCubeIndex r x
    have inC := (mem_bufferedCube r k x).mpr rfl
    have near := mem_ball.mp ((bufferedCube_geometry dp rp).2.2 k inC)
    have bounded : dist (bufferedCubeCenter r k) o≤S := by
      dsimp only [S]
      have tri := dist_triangle (bufferedCubeCenter r k) x o
      rw [dist_comm (bufferedCubeCenter r k) x] at tri
      linarith only [tri,mem_closedBall.mp hx,near,rp]
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,bounded⟩,mem_ball.mpr (by linarith only [rp,near])⟩
    all_goals
      intro i
      have coord : |(k i:ℝ)*h-o i|≤S := (PiLp.dist_apply_le (p:=2) (bufferedCubeCenter r k) o i).trans bounded
    · apply Int.ceil_le.mpr; apply (div_le_iff₀ hp).mpr; linarith only [(abs_le.mp coord).1]
    · apply Int.le_floor.mpr; apply (le_div_iff₀ hp).mpr; linarith only [(abs_le.mp coord).2]
  · intro k hk
    have bound : dist (bufferedCubeCenter r k) o≤R+4*r*N+r := (Finset.mem_filter.mp hk).2
    refine ⟨mem_ball.mpr (by linarith only [bound,margin,rd,rp,Rp]),?_,?_⟩
    · intro x hx
      apply mem_ball.mpr
      linarith only [dist_triangle x (bufferedCubeCenter r k) o,mem_ball.mp hx,bound,ratio,margin,rd,Rp]
    · intro x hx
      exact mem_closedBall.mpr (by linarith only [dist_triangle x (bufferedCubeCenter r k) o,mem_ball.mp hx,bound,margin])
  · have count (i : Fin d) : (((Finset.Icc (lo i) (hi i)).card:ℕ):ℝ)≤1+240*(R/r)*Real.sqrt d := by
      rw [Int.card_Icc]
      by_cases sign : 0≤hi i+1-lo i
      · have cast : (((hi i+1-lo i).toNat:ℕ):ℝ)=(hi i:ℝ)+1-(lo i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg sign
        rw [cast]
        have a := Int.le_ceil ((o i-S)/h)
        have b := Int.floor_le ((o i+S)/h)
        have width : 2*S/h≤240*(R/r)*Real.sqrt d := by
          apply (div_le_iff₀ hp).mpr
          have eq : 240*(R/r)*Real.sqrt d*h=2*(1.2*R) := by
            dsimp only [h]; field_simp; ring
          rw [eq]; linarith only [large]
        dsimp only [lo,hi]
        linarith only [a,b,width,show (o i+S)/h-(o i-S)/h=2*S/h by ring]
      · rw [Int.toNat_eq_zero.mpr (by omega),Nat.cast_zero]; positivity
    apply (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans
    rw [Pi.card_Icc,Nat.cast_prod]
    exact (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => count i)).trans_eq (by simp)

/-- Two distinct mesh indices of one color differ by at least a whole residue
period in one real coordinate. There are exactly m^d coordinate colors. -/
theorem child_mesh_color_separation (hd : 0<d) {r : ℝ} (rp : 0<r) (m : ℕ) [NeZero m] :
    Fintype.card (Fin d → ZMod m)=m^d ∧ ∀ (k j : GridIndex d), k≠j →
      (∀ i, (k i : ZMod m)=(j i : ZMod m)) →
      (m:ℝ)*(r/(100*Real.sqrt d))≤dist (bufferedCubeCenter r k) (bufferedCubeCenter r j) := by
  refine ⟨by simp,?_⟩
  intro k j ne color
  obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (color i)
  have sep := Int.natAbs_le_of_dvd_ne_zero dvd (sub_ne_zero.mpr (Ne.symm diff))
  have sep' : (m:ℝ)≤|(k i:ℝ)-(j i:ℝ)| := by
    rw [abs_sub_comm]
    exact_mod_cast (show (m:ℤ)≤|j i-k i| by simpa only [← Int.natCast_natAbs,Int.natAbs_natCast] using
      (Int.ofNat_le.mpr sep))
  let h := r/(100*Real.sqrt d)
  have hp : 0<h := by dsimp only [h]; positivity
  have coord : |(k i:ℝ)*h-(j i:ℝ)*h|≤dist (bufferedCubeCenter r k) (bufferedCubeCenter r j) :=
    PiLp.dist_apply_le (p:=2) (bufferedCubeCenter r k) (bufferedCubeCenter r j) i
  rw [← sub_mul,abs_mul,abs_of_pos hp] at coord
  exact (mul_le_mul_of_nonneg_right sep' hp.le).trans coord

end Capacity.Paper62

