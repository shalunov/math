module

public import Minkowski50.RoundLink

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

lemma Reduced.mono {A : Mat n} {m M : ℝ} (h : Reduced A m) (hm : m ≤ M) :
    Reduced A M := by
  obtain ⟨U,hU,hb⟩ := h
  exact ⟨U,hU,fun i => (hb i).trans hm⟩

theorem mahler (hn : 0 < n) {a D : ℝ} (ha : 0 < a) (hd : 0 < D) :
    ∃ b M : ℝ, 0 < b ∧ 0 < M ∧
      ∀ A : Mat n, A.det ≠ 0 → a ≤ short A → A.det^2 ≤ D → b ≤ A.det^2 ∧ Reduced A M := by
  induction n,hn using Nat.le_induction generalizing a D with
  | base =>
    refine ⟨a,D,ha,hd,?_⟩
    intro A _ h h'
    rw [one_eq] at h
    refine ⟨h,1,Uni.one,?_⟩
    rw [Matrix.mul_one]
    intro i
    fin_cases i
    simpa [squared,Matrix.col] using h'
  | succ s hs ih =>
    obtain ⟨b,M,hb,hM,hi⟩ := ih (a:=3*a/4) (D:=D/a) (by positivity) (by positivity)
    refine ⟨a*b,D/b+M,by positivity,by positivity,?_⟩
    intro A hA hh hu
    obtain ⟨B,C,V,h,hm⟩ := first_link hs (by omega) hA
    have hc : 3*a/4 ≤ short C := by linarith [h.quotient hs hA]
    have hc' : C.det^2 ≤ D / a := by
      rw [le_div_iff₀ ha, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hh.trans hm.ge) (sq_nonneg _)).trans
        (h.det.symm.le.trans hu)
    obtain ⟨hc₀,hr⟩ := hi C (h.invert hA).2 hc hc'
    have hb' : B.det^2 ≤ D / b := by
      rw [le_div_iff₀ hb]
      exact (mul_le_mul_of_nonneg_left hc₀ (sq_nonneg _)).trans (h.det.symm.le.trans hu)
    exact ⟨(mul_le_mul (hh.trans hm.ge) hc₀ hb.le (sq_nonneg _)).trans h.det.symm.le,
      (h.lift hA hM.le hr).mono (by linarith)⟩

end Inhomogeneous.Frame
end
