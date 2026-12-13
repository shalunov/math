module

public import Minkowski50.HNArith
public import Minkowski50.ScaleHN
public import Minkowski50.Boundary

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

open Real Inhomogeneous.Cert
variable {A : Mat n} {B : Mat r} {C : Mat s} {W : Matrix (Fin r) (Fin s) ℝ}

lemma Link.above_B (h : Link A B C W) (ha : A.det ≠ 0) {a : ℝ} (hl : Above A a) :
    Above B a := by
  intro p
  obtain ⟨q,hq,he⟩ := h.child_B ha p
  rw [←he,←hq];exact hl q

lemma Link.above_C (h : Link A B C W) (ha : A.det ≠ 0) {a : ℝ} (hh : 1 ≤ a)
    (hl : Above A a) (hb : B.det^2 = a^r) :
    Above C a := by
  intro p
  obtain ⟨q,hq,he⟩ := h.child_C ha p
  have ht := hl q
  rw [he,hq,pow_add,hb] at ht
  exact le_of_mul_le_mul_left ht (pow_pos (zero_lt_one.trans_le hh) _)

lemma block_min {a : ℝ} (hl : Above A a) (h : Link A B C W) (ha : A.det ≠ 0) :
    a^r ≤ B.det^2 := by
  have hi := h.above_B ha hl (whole r)
  rw [gram_whole] at hi
  exact hi

lemma min_full (ha : A.det ≠ 0) (p : Pack n) (hk : p.k = n) :
    A.det^2 ≤ gram A p := by
  obtain ⟨k,X,hz,hf⟩ := p
  change k=n at hk
  subst k
  change A.det^2 ≤ vol (A*X)
  rw [vol_right,vol_sq]
  exact le_mul_of_one_le_right (sq_nonneg _) (hz.det_ge hf)

def AllBasic (n : ℕ) := ∀ i, 0 < i → i ≤ n → Basic stableCases i

lemma AllBasic.to_lower (ih : AllBasic n) (hk : 0 < r) (hs : r ≤ n) (hB : Stable B) :
    12*M B ≤ r := by
  exact sub_nonneg.mp ((ih r hk hs _ _ (Cubic B)
    ⟨B,hB,rfl,rfl,Iff.rfl⟩).1)

lemma normal_bound (ha : A.det ≠ 0) (hn : 0 < n) {u : ℝ}
    (hu : 1 ≤ u) (hl : Above A u) (he : A.det^2 = u^n) (ih : AllBasic n) :
    12*M A ≤ n*u := by
  obtain ⟨D,hd,hm,_⟩ := normal_stable ha hn hu hl he
  linarith [mul_le_mul_of_nonneg_right (ih.to_lower hn le_rfl hd) (zero_le_one.trans hu)]

def ProfileBound (A : Mat n) (a : ℝ) :=
  12*M A ≤ n-1+A.det^2 ∧
  ∃ (r : ℕ) (D : Mat r) (t : ℝ), 0 < r ∧ r ≤ n ∧ a ≤ t ∧ A.det^2 ≤ t^n ∧
    t^r ≤ A.det^2 ∧ Stable D ∧ t * short (dual A) ≤ short (dual D) ∧
    12*M A ≤ (n:ℝ) + (1+t)*log (A.det^2)/2 - t*(r-12*M D)

lemma profile_single (ha : A.det ≠ 0) (hn : 0 < n) {a u : ℝ}
    (hu : 1 ≤ u) (hle : a ≤ u) (hl : Above A u) (he : A.det^2 = u^n) (ih : AllBasic n) :
    ProfileBound A a := by
  obtain ⟨D,hd,hm,hs⟩ := normal_stable ha hn hu hl he
  refine ⟨?_,n,D,u,hn,le_rfl,hle,he.le,he.ge,hd,hs,?_⟩
  · rw [he]
    exact (normal_bound ha hn hu hl he ih).trans (lever' hu)
  · rw [he]
    linarith [lever (r:=n) hu le_rfl]

end Inhomogeneous.Frame
end
