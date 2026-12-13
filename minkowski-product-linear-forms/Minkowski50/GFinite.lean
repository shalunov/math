module

public import Minkowski50.LinkPack
public import Minkowski50.SplitMean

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

variable {A : Mat n}
open Real

lemma gram_key {p q : Pack n} (h : key A p = key A q) :
    p.k = q.k ∧ gram A p = gram A q := by
  refine ⟨congrArg Sigma.fst h,?_⟩
  have he : dil A 0 = A := by
    have h0 : scale (0 : Euc n) = (fun _ => 1) := by
      ext i
      simp [scale,dlog,mu]
    rw [dil,h0, Matrix.diagonal_one, Matrix.one_mul]
  calc
    gram A p = gram (dil A 0) p := by rw [he]
    _ = gram (dil A 0) q := by rw [gram_cauchy,gram_cauchy,h]
    _ = gram A q := by rw [he]

lemma finite_grams (ha : A.det ≠ 0) (x : ℝ) :
    Set.Finite {z : ℕ × ℝ | ∃ p : Pack n, gram A p ≤ x ∧ z = (p.k,gram A p)} := by
  let d := fun (r : ℕ) (_ : Rows n r) => √((r.factorial:ℝ) * x)
  let f := fun v : Mark A => ((rep v).k,gram A (rep v))
  refine ((finite_keys A ha d).image f).subset ?_
  rintro y ⟨p,hp,rfl⟩
  let v := mark A p
  obtain ⟨he,hg⟩ := gram_key (show key A (rep v) = key A p from key_rep v)
  refine ⟨v,?_,Prod.ext he hg⟩
  intro h
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have hh := minor_sq_le (A*(rep v).X) h
  rw [Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hg.trans_le hp) (Nat.cast_nonneg _))

def Above (A : Mat n) (a : ℝ) : Prop := ∀ p : Pack n, a^p.k ≤ gram A p

def slope (z : ℕ × ℝ) : ℝ := z.2 ^ ((z.1:ℝ)⁻¹)

lemma slope_pow (ha : A.det ≠ 0) (p : Pack n) (h : 0 < p.k) :
    slope (p.k, gram A p) ^ p.k = gram A p :=
  Real.rpow_inv_natCast_pow (gram_pos ha p).le h.ne'

lemma slope_low (ha : A.det ≠ 0) (p : Pack n) {a : ℝ}
    (hh : 1 ≤ a) (hl : Above A a) : 1 ≤ gram A p :=
  (one_le_pow₀ hh).trans (hl p)

lemma slope_min (ha : A.det ≠ 0) (hn : 0 < n) {a : ℝ}
    (ha' : 1 ≤ a) (hl : Above A a) :
    ∃ (p : Pack n) (t : ℝ), 0 < p.k ∧ a ≤ t ∧ gram A p = t^p.k ∧ Above A t := by
  let D := A.det^2
  let T := slope (n,D)
  have hw : gram A (whole n) = D := gram_whole A
  have hg : 1 ≤ D := hw ▸ slope_low ha (whole n) ha' hl
  have ht : 1 ≤ T := Real.one_le_rpow hg (by positivity)
  have ht' : T^n = D := Real.rpow_inv_natCast_pow (zero_le_one.trans hg) hn.ne'
  let S := {z : ℕ × ℝ | 0 < z.1 ∧ ∃ p : Pack n, gram A p ≤ D ∧ z = (p.k,gram A p)}
  have hs : S.Finite := (finite_grams ha D).subset (fun _ h => h.2)
  have hs' : (n,D) ∈ S := ⟨hn,whole n,hw.le,by rw [hw];rfl⟩
  obtain ⟨z,⟨hz,p,hp,rfl⟩,hmin⟩ := Set.exists_min_image S slope hs ⟨_,hs'⟩
  change 0 < p.k at hz
  let t := slope (p.k,gram A p)
  have ht₀ : 0 ≤ t := Real.rpow_nonneg (gram_pos ha p).le _
  have hp' : t^p.k = gram A p := slope_pow ha p hz
  have hat : a ≤ t := by
    by_contra! ht
    have hh := pow_lt_pow_left₀ ht ht₀ hz.ne'
    exact hh.not_ge ((hl p).trans hp'.ge)
  have hT : t ≤ T := hmin _ hs'
  refine ⟨p,t,hz,hat,hp'.symm,?_⟩
  intro q
  by_cases he : q.k = 0
  · rw [he,pow_zero]; exact slope_low ha q ha' hl
  have hq := Nat.pos_of_ne_zero he
  by_cases hc : gram A q ≤ D
  · have hi : t ≤ slope (q.k,gram A q) := hmin _ ⟨hq,q,hc,rfl⟩
    exact (pow_le_pow_left₀ ht₀ hi _).trans (slope_pow ha q hq).le
  · exact (pow_le_pow_left₀ ht₀ hT _).trans ((pow_le_pow_right₀ ht q.le).trans
      (ht'.trans_le (not_le.mp hc).le))

end Inhomogeneous.Frame
end
