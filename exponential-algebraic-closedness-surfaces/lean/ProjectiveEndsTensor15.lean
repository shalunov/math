module
public import ProjectiveEndsGrowth15
@[expose] public section
noncomputable section
open Polynomial Set Complex
namespace EAC.ResultI.Pivot15.Ends

def grid (R:ℝ) (d:ℕ) (i:Fin (d+1)):ℂ:=((|R|+1+(i.val:ℝ):ℝ):ℂ)
theorem grid_far (R:ℝ) (d:ℕ) (i:Fin (d+1)):R<‖grid R d i‖:=by
  rw [grid,norm_real,Real.norm_of_nonneg (by positivity)];linarith [le_abs_self R, Nat.cast_nonneg (α:=ℝ) i.val]
theorem grid_inj (R:ℝ) (d:ℕ):Function.Injective (grid R d):=by
  intro i j e;apply Fin.ext
  have u:=Complex.ofReal_injective e
  exact_mod_cast add_left_cancel u

abbrev L (R:ℝ) (d:ℕ):Fin (d+1)→ℂ[X]:=Lagrange.basis Finset.univ (grid R d)
def Tensor (R:ℝ) (d:ℕ) (f:ℂ→ℂ→ℂ) (x y:ℂ):ℂ:=
  ∑i,∑j,(L R d i).eval x*(L R d j).eval y*f (grid R d i) (grid R d j)

private theorem lag (R:ℝ) (d:ℕ) (f:ℂ→ℂ) (h:∃p:ℂ[X],p.natDegree≤d ∧ ∀z,f z=p.eval z)
    (x:ℂ):f x=∑i,(L R d i).eval x*f (grid R d i):=by
  obtain ⟨p,pd,hp⟩:=h
  let s:=Finset.univ (α:=Fin (d+1))
  have deg:p.degree<s.card:=by
    have h':p.degree≤(d:WithBot ℕ):=degree_le_of_natDegree_le pd
    exact h'.trans_lt (by rw [show s.card=d+1 by simp [s]];exact_mod_cast Nat.lt_succ_self d)
  have eq:=Lagrange.eq_interpolate (s:=s) (grid_inj R d).injOn deg
  have ev:=congrArg (fun q:ℂ[X]=>q.eval x) eq
  simpa only [hp,L,Lagrange.interpolate_apply,s,eval_finsetSum,eval_mul,eval_C,mul_comm] using ev

/-- Entire exterior polynomial-growth data on coordinate lines has
one bivariate polynomial extension, using only values at an exterior grid.
Nothing is initially assumed on the missing compact bidisk. -/
theorem exterior_tensor (R:ℝ) (d:ℕ) (f:ℂ→ℂ→ℂ)
    (hor:∀y,R<‖y‖→∃p:ℂ[X],p.natDegree≤d ∧ ∀x,f x y=p.eval x)
    (ver:∀x,R<‖x‖→∃p:ℂ[X],p.natDegree≤d ∧ ∀y,f x y=p.eval y):
    ∀x y,R<‖x‖∨R<‖y‖→f x y=Tensor R d f x y:=by
  intro x y side
  have hX (x y) (hy:R<‖y‖):f x y=∑i,(L R d i).eval x*f (grid R d i) y:=
    lag R d (fun x=>f x y) (hor y hy) x
  have hY (x y) (hx:R<‖x‖):f x y=∑j,(L R d j).eval y*f x (grid R d j):=
    lag R d (f x) (ver x hx) y
  rcases side with hx|hy
  · rw [hY x y hx];simp_rw [fun j=>hX x (grid R d j) (grid_far R d j),Finset.mul_sum]
    rw [Finset.sum_comm];unfold Tensor;congr 1;ext i;congr 1;ext j;ring
  rw [hX x y hy];simp_rw [fun i=>hY (grid R d i) y (grid_far R d i),Finset.mul_sum]
  unfold Tensor;congr 1;ext i;congr 1;ext j;ring
end EAC.ResultI.Pivot15.Ends
end
