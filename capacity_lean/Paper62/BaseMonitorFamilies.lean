import Paper62.MonitorFamilyCost

/-! The two finite families used in the first-crossing argument of Proposition 4.1. -/
noncomputable section
open Set Metric
open scoped Classical
namespace Capacity.Paper62

structure MonitorFamily (d : ℕ) (o : Space d) (r mesh lo top : ℝ) where
  centers : Finset (Space d)
  radii : Finset ℝ
  core : (centers : Set (Space d)) ⊆ closedBall o r
  grid : ∀ y ∈ closedBall o r, ∃ z ∈ centers, dist y z ≤ mesh
  boundary : ∀ y ∈ sphere o r, ∃ z ∈ centers, z ∈ sphere o r ∧ dist y z ≤ mesh
  bottom : lo ∈ radii
  last : top ∈ radii
  range : ∀ ρ ∈ radii, ρ ∈ Icc lo top
  scales : ∀ t, lo ≤ t → t ≤ top → ∃ ρ ∈ radii, t ≤ ρ ∧ ρ ≤ 2*t
  centers_count : (centers.card:ℝ) ≤ 2*(1+2*r/mesh)^d
  radii_count : (radii.card:ℝ) ≤ top/lo+2

theorem exists_monitor_family {d : ℕ} (hd : 0 < d) (o : Space d) {r mesh lo top : ℝ}
    (hr : 0 ≤ r) (hm : 0 < mesh) (hl : 0 < lo) (ht : lo ≤ top) :
    Nonempty (MonitorFamily d o r mesh lo top) := by
  obtain ⟨G,core,grid,boundary,ng⟩ := exists_monitor_grid_card hd o hr hm
  obtain ⟨S,low,high,range,ns,scales⟩ := exists_monitor_radii_card hl ht
  exact ⟨⟨G,S,core,grid,boundary,low,high,range,scales,ng,ns⟩⟩

namespace MonitorFamily
variable {d : ℕ} {o : Space d} {r mesh lo top : ℝ}

def tests (F : MonitorFamily d o r mesh lo top) (weight : ℝ) : Finset (Space d × ℝ × ℝ) :=
  (F.centers ×ˢ F.radii).image fun p => (p.1,p.2,weight*p.2^6)

theorem test_spec (F : MonitorFamily d o r mesh lo top) {w : ℝ} {p : Space d × ℝ × ℝ}
    (hp : p ∈ F.tests w) : p.1 ∈ F.centers ∧ p.2.1 ∈ F.radii ∧ p.2.2 = w*p.2.1^6 := by
  obtain ⟨⟨x,s⟩,h,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨(Finset.mem_product.mp h).1,(Finset.mem_product.mp h).2,rfl⟩

theorem tests_card (F : MonitorFamily d o r mesh lo top) (w : ℝ) {R : ℝ}
    (large : 7 ≤ R) (hm : 1 ≤ mesh) (hr : 0 ≤ r) (rR : r ≤ 2.7*R) (hl : 1 ≤ lo) (ht : 0 ≤ top) (tR : top ≤ R) :
    ((F.tests w).card:ℝ) ≤ 4*R^(2*d+1) :=
  (Nat.cast_le.mpr (Finset.card_image_le)).trans (monitor_family_card large hm hr rR hl ht tR F.centers F.radii F.centers_count F.radii_count)

end MonitorFamily
end Capacity.Paper62
