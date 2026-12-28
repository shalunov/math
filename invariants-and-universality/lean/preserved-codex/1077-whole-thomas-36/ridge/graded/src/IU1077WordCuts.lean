import IU1077PeriodicStage
import Mathlib.GroupTheory.FreeGroup.Reduce
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

theorem subleft {u v : Word} (h : IsReduced (u++v)) : IsReduced u :=
  h.infix ⟨[],v,rfl⟩

theorem subright {u v : Word} (h : IsReduced (u++v)) : IsReduced v :=
  h.infix ⟨u,[],by simp⟩

theorem inv_red {u : Word} (h : IsReduced u) : IsReduced (invRev u) :=
  IsReduced.of_reduce_eq (by rw [reduce_invRev,h.reduce_eq])

theorem join_ne {x y : Fin 2 × Bool} {u v : Word}
    (hu : IsReduced (x::u)) (hv : IsReduced (y::v)) (ne : x ≠ y) :
    IsReduced (invRev (x::u) ++ y::v) := by
  have j : IsReduced (invRev [x] ++ [y]) := by
    rw [show invRev [x] = [(x.1,!x.2)] by rfl,cons_append,nil_append,isReduced_cons_cons]
    refine ⟨?_,IsReduced.singleton⟩
    change x.1 = y.1 → (!x.2) = y.2
    intro t
    have n : x.2 ≠ y.2 := fun e => ne (Prod.ext t e)
    cases l : x.2 <;> cases r : y.2 <;> simp_all
  have a := inv_red hu
  rw [invRev_cons] at a ⊢
  have k := IsReduced.append_overlap j (L₃ := v) hv (by simp)
  exact IsReduced.append_overlap a k (by simp [invRev])

theorem common (u v : Word) (hu : IsReduced u) (hv : IsReduced v) :
    ∃ s x y : Word, u = s++x ∧ v = s++y ∧ IsReduced (invRev x ++ y) := by
  induction u generalizing v with
  | nil => exact ⟨[],[],v,rfl,rfl,hv⟩
  | cons a l ih =>
    cases v with
    | nil => exact ⟨[],a::l,[],rfl,rfl,by rw [append_nil]; exact inv_red hu⟩
    | cons b r =>
      by_cases n : a = b
      · subst b
        obtain ⟨z,x,y,h,k,j⟩ := ih r (subright (u := [a]) hu) (subright (u := [a]) hv)
        exact ⟨a::z,x,y,by rw [h]; rfl,by rw [k]; rfl,j⟩
      exact ⟨_,_,_,show a::l = []++(a::l) from rfl,rfl,join_ne hu hv n⟩

end
end IU1077.Graded.Cancellation
