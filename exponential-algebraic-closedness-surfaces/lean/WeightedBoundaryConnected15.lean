module
public import WeightedGenericCurve15
public import Mathlib.Analysis.InnerProductSpace.Basic
@[expose] public section
noncomputable section
open Set Finset
open scoped RealInnerProductSpace
namespace EAC.ResultI.Weighted15
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Intersection pairing in a real Hodge-index frame. -/
def intersection (x y:ℝ×V) : ℝ:=x.1*y.1-(inner ℝ x.2 y.2)

theorem intersection_symm (x y:ℝ×V) : intersection x y=intersection y x := by
  simp [intersection,mul_comm,real_inner_comm]

theorem hodge_orthogonal (x y:ℝ×V) (hx:0 < intersection x x)
    (xy:intersection x y=0) (hy:0 ≤ intersection y y) : y=0 := by
  have a : ‖x.2‖ < |x.1| := by
    simp only [intersection,real_inner_self_eq_norm_sq] at hx
    nlinarith [sq_abs x.1,norm_nonneg x.2,abs_nonneg x.1]
  have b : ‖y.2‖ ≤ |y.1| := by
    simp only [intersection,real_inner_self_eq_norm_sq] at hy
    nlinarith [sq_abs y.1,norm_nonneg y.2,abs_nonneg y.1]
  have c : |x.1| * |y.1| ≤ ‖x.2‖ * ‖y.2‖ := by
    rw [←abs_mul,show x.1*y.1=(inner ℝ x.2 y.2) from sub_eq_zero.mp xy]
    exact abs_real_inner_le_norm _ _
  by_cases e:y.1=0
  · have e₂:y.2=0 := norm_le_zero_iff.mp (by simpa [e] using b)
    exact Prod.ext e e₂
  · have strict:=mul_lt_mul_of_pos_right a (abs_pos.mpr e)
    exact False.elim (strict.not_ge (c.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))))

def pairLin (x:ℝ×V) : (ℝ×V) →ₗ[ℝ] ℝ where
  toFun := intersection x
  map_add' y z := by simp [intersection,inner_add_right,mul_add];ring
  map_smul' r y := by simp [intersection,inner_smul_right];ring

theorem intersect_add (x y z:ℝ×V) : intersection (x+y) z=intersection x z+intersection y z := by
  rw [intersection_symm,(show intersection z (x+y)=intersection z x+intersection z y from (pairLin z).map_add x y),
    intersection_symm z x,intersection_symm z y]

/-- A nef, positive-square boundary cannot split across any prescribed
nonempty partition into two disjoint nonzero effective pieces. An ample
test class certifies that neither part is numerically zero. -/
theorem effective_boundary_edge {I:Type} [Fintype I] [DecidableEq I] (v:I→ℝ×V) (h:ℝ×V)
    (ample:∀i,0 < intersection h (v i)) (nef:∀i,0 ≤ intersection (∑j,v j) (v i))
    (big:0 < intersection (∑i,v i) (∑i,v i)) (s:Finset I)
    (left:s.Nonempty) (right:sᶜ.Nonempty) :
    ∃ i∈s,∃j∈sᶜ,intersection (v i) (v j)≠0 := by
  classical
  by_contra! no
  let A:=∑i∈s,v i
  let B:=∑i∈sᶜ,v i
  let D:=∑i,v i
  have AB : A+B=D := Finset.sum_add_sum_compl s v
  have on (H:ℝ×V) (t:Finset I) : intersection H (∑i∈t,v i)=∑i∈t,intersection H (v i) :=
    map_sum (pairLin H) _ _
  have an:A≠0 := by
    have p:=Finset.sum_pos (s:=s) (fun j _=>ample j) left
    rw [←on] at p
    intro e;change 0 < intersection h A at p;rw [e] at p;simpa [intersection] using p
  have bn:B≠0 := by
    have p:=Finset.sum_pos (s:=sᶜ) (fun j _=>ample j) right
    rw [←on] at p
    intro e;change 0 < intersection h B at p;rw [e] at p;simpa [intersection] using p
  have ort : intersection A B=0 := by
    rw [intersection_symm];dsimp only [A];rw [on]
    apply Finset.sum_eq_zero
    intro i hi
    rw [intersection_symm];dsimp only [B];rw [on]
    exact Finset.sum_eq_zero (fun j hj=>no i hi j hj)
  have aa : 0 ≤ intersection A A := by
    have p:=Finset.sum_nonneg (s:=s) (fun i _=>nef i)
    rw [←on] at p
    change 0 ≤ intersection D A at p
    rwa [←AB,intersect_add,intersection_symm B A,ort,add_zero] at p
  have bb : 0 ≤ intersection B B := by
    have p:=Finset.sum_nonneg (s:=sᶜ) (fun i _=>nef i)
    rw [←on] at p
    change 0 ≤ intersection D B at p
    rwa [←AB,intersect_add,ort,zero_add] at p
  have add : intersection D D=intersection A A+intersection B B := by
    rw [←AB,intersect_add]
    have r (x y z:ℝ×V):intersection x (y+z)=intersection x y+intersection x z := (pairLin x).map_add y z
    rw [r,r,intersection_symm B A,ort,add_zero,zero_add]
  change 0 < intersection D D at big
  rw [add] at big
  by_cases p:0 < intersection A A
  · exact bn (hodge_orthogonal A B p ort bb)
  · have p':0 < intersection B B:=by linarith
    exact an (hodge_orthogonal B A p' ((intersection_symm B A).trans ort) aa)

end EAC.ResultI.Weighted15
end
