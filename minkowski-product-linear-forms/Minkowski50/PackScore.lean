module

public import Minkowski50.PackPair
public import Minkowski50.PackKeys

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

open Real

def score (A : Mat n) (p : Pack n) (a : ℝ) := log (gram A p) + (p.k:ℝ)*a
def Short (A : Mat n) (p : Pack n) (a : ℝ) :=
  ∀ q : Pack n, score A p a ≤ score A q a ∧
    (p.k ≠ q.k → score A p a < score A q a)

lemma Short.of_eq {A : Mat n} {p q : Pack n} {a : ℝ} (h : Short A p a)
    (hk : q.k = p.k) (hg : score A q a = score A p a) : Short A q a := by
  intro u
  rw [hg,hk]
  exact h u

lemma short_nest_aux {A : Mat n} (ha : A.det ≠ 0) {p q : Pack n} {a b : ℝ}
    (hp : Short A p a) (hq : Short A q b) (hab : b ≤ a) : Over q.X p.X := by
  by_contra hn
  obtain ⟨u,v,hu,hv,hm⟩ := submod ha p q hn
  have h₁ := (hp u).2 hu.ne'
  have h₂ := (hq v).1
  have h₃ := Real.log_le_log (mul_pos (gram_pos ha u) (gram_pos ha v)) hm
  rw [Real.log_mul (gram_pos ha u).ne' (gram_pos ha v).ne',
      Real.log_mul (gram_pos ha p).ne' (gram_pos ha q).ne'] at h₃
  have hk : (u.k:ℝ) + v.k = p.k+ (q.k:ℝ) := by exact_mod_cast hv
  have ht : (u.k:ℝ) < p.k := by exact_mod_cast hu
  unfold score at h₁ h₂
  linarith only [h₁,h₂,h₃,congrArg (fun x => x*b) hk,
    mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hab)]

lemma short_nest {A : Mat n} (ha : A.det ≠ 0) {p q : Pack n} {a b : ℝ}
    (hp : Short A p a) (hq : Short A q b) (hk : p.k ≤ q.k) : Over q.X p.X := by
  rcases hk.eq_or_lt with he|hlt
  · have hx := (hp q).1
    have hy := (hq p).1
    have hz : score A q a = score A p a := by
      unfold score at hx hy ⊢
      rw [he] at hx hy ⊢
      linarith only [hx,hy]
    exact short_nest_aux ha hp (hp.of_eq he.symm hz) le_rfl
  · apply short_nest_aux ha hp hq
    by_contra! hlt'
    have hk' : (p.k:ℝ) < q.k := by exact_mod_cast hlt
    have hx := (hp q).1
    have hy := (hq p).1
    unfold score at hx hy
    linarith only [hx,hy,mul_pos (sub_pos.mpr hk') (sub_pos.mpr hlt')]

lemma equal_key {A : Mat n} {B : Mat n} (ha : A.det ≠ 0) {p q : Pack n}
    (hk : p.k = q.k) (ho : Over q.X p.X) (h : gram A p = gram A q) : key B p = key B q := by
  obtain ⟨i,X,hx,hfx⟩ := p
  obtain ⟨j,Y,hy,hfy⟩ := q
  change i = j at hk
  subst j
  change Over Y X at ho
  obtain ⟨C,hC⟩ := ho
  change X = Y*C at hC
  subst X
  change vol (A*(Y*C)) = vol (A*Y) at h
  rw [←Matrix.mul_assoc,vol_right] at h
  have hp := (full_pos _).mp (((full_sq _).mpr ha).mul hfy)
  have he : C.det^2 = 1 := mul_left_cancel₀ hp.ne' (h.trans (mul_one _).symm)
  have hd : |C.det| = 1 := by nlinarith [sq_abs C.det,abs_nonneg C.det]
  exact congrArg (Sigma.mk (β:=fun r => Rows n r → ℝ) i)
    (show (fun f => |minor (B*(Y*C)) f|) = fun f => |minor (B*Y) f| from
      funext (fun f => by rw [← Matrix.mul_assoc,minor_right,abs_mul,hd,mul_one]))

lemma short_tie {A B : Mat n} (ha : A.det ≠ 0) {p q : Pack n} {a : ℝ}
    (h : Short A p a) (he : score A q a = score A p a) : key B p = key B q := by
  have hk : p.k = q.k := Classical.byContradiction (fun hn => ((h q).2 hn).ne he.symm)
  refine equal_key ha hk (short_nest ha h (h.of_eq hk.symm he) hk.le) ?_
  unfold score at he
  rw [hk] at he
  have hh := congrArg exp (add_right_cancel he)
  rw [exp_log (gram_pos ha q),exp_log (gram_pos ha p)] at hh
  exact hh.symm

end Inhomogeneous.Frame
end
