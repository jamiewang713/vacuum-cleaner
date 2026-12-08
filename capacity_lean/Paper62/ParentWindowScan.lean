import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! Counting the full child groups, isolated exceptional starts and final remainder
in the scan on pages 25–26. -/
noncomputable section
open scoped Classical
namespace Capacity.Paper62

private def intervalCount (p : ℕ → Prop) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter p).card

private theorem count_split (p : ℕ → Prop) {a b c : ℕ} (ab : a≤b) (bc : b≤c) :
    intervalCount p a b+intervalCount p b c=intervalCount p a c := by
  unfold intervalCount
  rw [← Finset.Ico_union_Ico_eq_Ico ab bc,Finset.filter_union,Finset.card_union_of_disjoint]
  exact (Finset.Ico_disjoint_Ico_consecutive a b c).mono (Finset.filter_subset ..) (Finset.filter_subset ..)

private theorem count_range (p : ℕ → Prop) (a L : ℕ) :
    intervalCount p a (a+L)=((Finset.range L).filter fun j => p (a+j)).card := by
  unfold intervalCount
  have eq : (Finset.range L).map (addLeftEmbedding a)=Finset.Ico a (a+L) := by
    rw [Finset.range_eq_Ico,Finset.map_add_left_Ico,add_zero]
  rw [← eq,Finset.filter_map,Finset.card_map]
  rfl

private theorem scan_groups (p bad : ℕ → Prop) (N L q : ℕ) (pos : 0<L)
    (group : ∀ a, a+L≤N → ¬bad a → q≤intervalCount p a (a+L))
    (a m : ℕ) (ends : a+m=N) : ∃ P D : ℕ, P*L+D=m ∧
      D≤intervalCount bad a N+L ∧ P*q≤intervalCount p a N := by
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    by_cases fit : L≤m
    · by_cases skip : bad a
      · obtain ⟨P,D,len,visits,hits⟩ := ih (m-1) (by omega) (a+1) (by omega)
        have one : intervalCount bad a (a+1)=1 := by simp [intervalCount,Nat.Ico_succ_singleton,Finset.filter_singleton,skip]
        have cut := count_split bad (show a≤a+1 by omega) (show a+1≤N by omega)
        have cut' := count_split p (show a≤a+1 by omega) (show a+1≤N by omega)
        exact ⟨P,D+1,by omega,by omega,by omega⟩
      · obtain ⟨P,D,len,visits,hits⟩ := ih (m-L) (by omega) (a+L) (by omega)
        have cut := count_split bad (show a≤a+L by omega) (show a+L≤N by omega)
        have cut' := count_split p (show a≤a+L by omega) (show a+L≤N by omega)
        have gained := group a (by omega) skip
        refine ⟨P+1,D,?_,by omega,?_⟩ <;> rw [Nat.add_mul,Nat.one_mul] <;> omega
    · exact ⟨0,m,by simp,by omega,by simp⟩

/-- The extra landing in each complete child group pays for exceptional
steps and the terminal incomplete group. Both quotas retain their ceilings. -/
theorem parent_window_scan (p bad : ℕ → Prop) (N L : ℕ) (long : 10≤L)
    (budget : (((Finset.range N).filter bad).card+L+1)*(L+1)≤N)
    (group : ∀ a, a+L≤N → ¬bad a →
      min L ⌈0.9*(L:ℝ)+1⌉₊≤((Finset.range L).filter fun j => p (a+j)).card) :
    ⌈0.9*(N:ℝ)+1⌉₊≤((Finset.range N).filter p).card := by
  let q := ⌈0.9*(L:ℝ)+1⌉₊
  have full : q≤L := Nat.ceil_le.mpr (by linarith only [show (10:ℝ)≤L by exact_mod_cast long])
  have groups (a : ℕ) (fit : a+L≤N) (ok : ¬bad a) := group a fit ok
  change ∀ a, a+L≤N → ¬bad a → min L q≤_ at groups
  simp only [min_eq_right full] at groups
  obtain ⟨P,D,len,visits,hits⟩ := scan_groups p bad N L q (by omega)
    (fun a ha ok => by rw [count_range]; exact groups a ha ok) 0 N (zero_add N)
  simp only [intervalCount,Nat.Ico_zero_eq_range] at visits hits
  have enough : D+1≤P := by
    by_contra! small
    have first := Nat.mul_le_mul_right L (show P≤D by omega)
    have last := Nat.mul_le_mul_right (L+1) (show D+1≤((Finset.range N).filter bad).card+L+1 by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at last
    omega
  have exactLength : (P:ℝ)*L+D=N := by exact_mod_cast len
  have count : (P:ℝ)*q≤((Finset.range N).filter p).card := by exact_mod_cast hits
  have surplus : (D:ℝ)+1≤P := by exact_mod_cast enough
  have quota : 0.9*(L:ℝ)+1≤(q:ℝ) := Nat.le_ceil _
  apply Nat.ceil_le.mpr
  nlinarith only [exactLength,count,surplus,Nat.cast_nonneg (α:=ℝ) D,
    mul_le_mul_of_nonneg_left quota (Nat.cast_nonneg (α:=ℝ) P)]

end Capacity.Paper62

