import Paper62.EscapeCapacity
import Capacity.NormalizedBallRadii
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! The finite grid and the geometric alternatives used for the buffered
charge on page 11. All numerical bounds show their dependence on d. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace Capacity.Paper62

theorem capacityGrid_card_le {d : ℕ} (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    ((capacityGrid x r).card : ℝ) ≤ (1+8*r*Real.sqrt d)^d := by
  let lo (i : Fin d) := ⌈(x i-2*r)*(2*Real.sqrt d)⌉
  let hi (i : Fin d) := ⌊(x i+2*r)*(2*Real.sqrt d)⌋
  have en (i : Fin d) : (((Finset.Icc (lo i) (hi i)).card : ℕ):ℝ) ≤ 1+8*r*Real.sqrt d := by
    rw [Int.card_Icc]
    by_cases h : 0 ≤ hi i+1-lo i
    · have he : (((hi i+1-lo i).toNat:ℕ):ℝ) = (hi i:ℝ)+1-(lo i:ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [he]
      have h₁ := Int.floor_le ((x i+2*r)*(2*Real.sqrt d))
      have h₂ := Int.le_ceil ((x i-2*r)*(2*Real.sqrt d))
      dsimp [hi,lo]
      linarith
    · rw [Int.toNat_eq_zero.mpr (by omega),Nat.cast_zero]
      positivity
  have hc : (capacityGrid x r).card ≤ (Finset.Icc lo hi).card := Finset.card_filter_le ..
  calc
    _ ≤ (((Finset.Icc lo hi).card : ℕ):ℝ) := by exact_mod_cast hc
    _ = ∏ i, (((Finset.Icc (lo i) (hi i)).card : ℕ):ℝ) := by rw [Pi.card_Icc,Nat.cast_prod]
    _ ≤ ∏ _i : Fin d, (1+8*r*Real.sqrt d) :=
      Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => en i)
    _ = _ := by simp

theorem capacityGrid_overlap {d : ℕ} (hd : 0 < d) (S : Finset (GridIndex d)) (w : Space d) :
    (((S.filter (fun k => w ∈ ball (capacityGridPoint k) 4)).card : ℕ):ℝ) ≤
      (1+16*Real.sqrt d)^d := by
  have sub : S.filter (fun k => w ∈ ball (capacityGridPoint k) 4) ⊆ capacityGrid w 2 := by
    intro k hk
    apply (mem_capacityGrid hd ..).mpr
    have h := Finset.mem_filter.mp hk
    change dist (capacityGridPoint k) w < 2*2
    rw [dist_comm]
    linarith [mem_ball.mp h.2]
  have hc := capacityGrid_card_le w (r := 2) (by norm_num)
  norm_num only [show (8:ℝ)*2 = 16 by norm_num] at hc
  exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans hc

/-- A tested ball reaching within 1.1 units of z either has its center
within four units or contains a quarter-radius ball in that neighborhood. -/
theorem buffered_charge_ball {d : ℕ} (z c : Space d) {r : ℝ} {y : Space d}
    (hy : y ∈ closedBall c r) (hnear : dist z y < 11/10) :
    c ∈ ball z 4 ∨ ∃ b : Space d, ball b (1/4) ⊆ closedBall c r ∩ ball z 4 := by
  by_cases hc : c ∈ ball z 4
  · exact Or.inl hc
  · right
    let L := dist z c
    have hl : 4 ≤ L := by simpa only [mem_ball,not_lt,dist_comm c z,L] using hc
    have hl₀ : 0 < L := by linarith
    let t := (5/2)/L
    let b := AffineMap.lineMap z c t
    have ht₀ : 0 ≤ t := le_of_lt (div_pos (by norm_num) hl₀)
    have ht₁ : t ≤ 1 := (div_le_iff₀ hl₀).mpr (by linarith)
    have htl : t*L = 5/2 := div_mul_cancel₀ _ hl₀.ne'
    have hleft : dist b z = 5/2 := by simpa only [b,dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht₀] using htl
    have hright : dist b c = L-5/2 := by
      rw [show b = AffineMap.lineMap z c t from rfl,dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht₁)]
      change (1-t)*L = _
      linarith
    have hreach : L ≤ dist z y+r := (dist_triangle z y c).trans (add_le_add le_rfl (mem_closedBall.mp hy))
    refine ⟨b,fun w hw => ⟨?_,?_⟩⟩
    · exact mem_closedBall.mpr ((dist_triangle w b c).trans (by linarith [mem_ball.mp hw]))
    · exact mem_ball.mpr ((dist_triangle w b z).trans_lt (by linarith [mem_ball.mp hw]))

theorem quarter_ball_volume_lower {d : ℕ} (hd : 0 < d) (b : Space d) :
    (1/(2*Real.sqrt d))^d ≤ volume.real (ball b (1/4)) := by
  obtain ⟨r,hr,hv⟩ := exists_ball_radius_of_volume hd (M := 1) zero_lt_one
  rw [ENNReal.ofReal_one] at hv
  have h := normalized_ball_radius_upper hd hr hv
  rw [Measure.real,Measure.addHaar_ball_center volume b,volume_ball_from_normalized hr hv (by norm_num : (0:ℝ)<1/4),
    ENNReal.toReal_ofReal (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_div_iff₀ (by positivity) hr).mpr
  linarith

end Capacity.Paper62
