import IU1077RankArms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

open Cancellation
variable (P : Parameters)

def Opposed (x y : Cell P.Label) := x.idx = y.idx ∧ (!x.pos) = y.pos ∧
  Commute (x.path⁻¹*y.path) (P.relator x.idx)

theorem peak_opposed {a b : Cell P.Label} (hp : Odd P.p.val)
    (ha : P.PureOne a.idx) (hb : P.PureOne b.idx)
    {l t : Disk P.Label}
    (m : ∀ v, Slides P.relator (l ++ a::b::t) v →
      load P.relator (l ++ a::b::t) ≤ load P.relator v)
    (bad : ¬ (FreeGroup.norm (a.word P.relator) <
      FreeGroup.norm (a.word P.relator*b.word P.relator) ∧
      FreeGroup.norm (b.word P.relator) < FreeGroup.norm (a.word P.relator*b.word P.relator))) :
    P.Opposed a b := by
  obtain ⟨i,x,u,hx,q,k⟩ := P.pure_one_arm ha
  obtain ⟨j,y,v,hy,r,g⟩ := P.pure_one_arm hb
  obtain ⟨d,hd⟩ := hp
  rw [hd] at k g
  obtain ⟨s₁,s₂⟩ := no_decrease P.relator m
  obtain ⟨e,h,f⟩ := minimal_pair k g s₁ s₂ bad
  change i = j at h
  subst j v
  obtain ⟨ix,yx⟩ := P.one_unique ha hb hx hy
  subst y
  refine ⟨ix,?_,?_⟩
  · change (!(if a.pos then x else !x)) = (if b.pos then x else !x) at f
    cases u : a.pos <;> cases v : b.pos <;> cases x <;> simp_all only
      [Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.not_false,reduceCtorEq]
  have p := Subgroup.mul_mem _ (Subgroup.inv_mem _ q) r
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at p
  rw [P.pure_one_eq ha hx]
  exact letter_power p _

end
end IU1077.Graded.Parameters
