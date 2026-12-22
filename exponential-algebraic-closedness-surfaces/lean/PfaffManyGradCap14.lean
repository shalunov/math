module
public import PfaffManyRegular14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open Lift14
variable {I J : Type} {d m:ℕ}
theorem jet_special (e:Fin m→Bool) (j:Fin m→Fin d) (H:ParamPoly I (d+m)) (q:I→ℝ) (k:Fin d) :
    specialise q (jetM e j H k)=jetM e j (specialise q H) k := by
  simp only [jetM,denom,weighted,deltaP,map_add,map_prod,map_mul,move_num,move_den,specialise,map_X,pderiv_map,map_sum]
  congr 1;apply Finset.sum_congr rfl;intro i _;by_cases eq:j i=k <;> simp [eq,move_den,move_num,pderiv_map]
theorem denom_special (e:Fin m→Bool) (j:Fin m→Fin d) (q:I→ℝ) : specialise q (denom e j)=denom e j := by
  simp only [denom,deltaP,map_prod,move_den,specialise,map_X]
def tiltedRow (e:Fin m→Bool) (j:Fin m→Fin d) (H:ParamPoly I (d+m)) (k:Fin d) : ParamPoly (I⊕Fin d) (d+m) :=
  newPar (jetM e j H k)-C (X (Sum.inr k : I⊕Fin d) : MvPolynomial (I⊕Fin d) ℝ)*denom e j
theorem tilted_at (e:Fin m→Bool) (j:Fin m→Fin d) (H:ParamPoly I (d+m)) (q:I→ℝ) (l:Space d) (k) :
    specialise (Sum.elim q l) (tiltedRow e j H k)=jetM e j (specialise q H) k-C (l k)*denom e j := by
  simp only [tiltedRow,map_sub,map_mul,new_at,jet_special,denom_special];simp [specialise]
theorem gd (e:Fin m→Bool) (j:Fin m→Fin d) (H:Poly (d+m)) : Differentiable ℝ (grad (energyM e j H)) := by
  apply differentiable_pi.mpr;intro k
  have eq : (fun x=>grad (energyM e j H) x k)=fun x=>energyM e j (jetM e j H k) x / energyM e j (denom e j) x := by
    funext x;apply (eq_div_iff (denom_ne e j x)).mpr;rw [mul_comm];exact (gradientM ..).symm
  rw [eq];exact ((esm _ _ _ 1).div (esm _ _ _ 1) (denom_ne e j)).differentiable (by simp)
theorem grad_cap (T:RootBound m) [Fintype I] (e:Fin m→Bool) (j:Fin m→Fin d) (H:ParamPoly I (d+m)) :
    ∃K,∀q,let E:=energyM e j (specialise q H); ∀l,Size (fun x=>grad E x=l ∧ (fderiv ℝ (grad E) x).det≠0) K := by
  let P:=tiltedRow e j H
  let A:Fin m→Atom (I⊕Fin d) (d+m):=axis e j
  obtain ⟨K,cap⟩:=T _ d A P
  refine ⟨K,fun q=>?_⟩
  let W:=specialise q H
  let E:=energyM e j W
  let w:=energyM e j (denom e j)
  change ∀l:Space d,Size (fun x=>grad E x=l ∧ (fderiv ℝ (grad E) x).det≠0) K
  intro l s hs
  let u:=Sum.elim q l
  let rows:=fun i=>specialise u (P i)
  have sub (x:Space d) (i:Fin d) : eval (lift e j x) (rows i)=w x*(grad E x i-l i) := by
    change eval _ (specialise (Sum.elim q l) (tiltedRow e j H i))=_
    rw [tilted_at,map_sub,map_mul,eval_C,gradientM]
    change w x*grad E x i-l i*w x=w x*(grad E x i-l i);ring
  have det : specialise u (contact (body A P))=jacobian (stack m (rawAxis e j) (fun i=>.polynomial (rows i))) := by
    rw [contact_at,body,all_map (fun i=>(A i).row) (fun i=>TConstraint.polynomial (P i)) (fun c=>c.instanceAt u)]
    apply congrArg jacobian;congr 1;funext i;exact axis_at e j i u
  have bound:=cap u (s.image (lift e j)) (by
    intro z hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz;obtain ⟨hit,reg⟩:=hs x hx
    refine ⟨?_,?_,?_⟩
    · intro i;simp [A,axis,Atom.hit,readPoly,specialise,lift,Fin.append_left,Fin.append_right]
    · intro i;change eval _ (rows i)=0;rw [sub,hit,sub_self,mul_zero]
    change eval _ (specialise u (contact _))≠0;rw [det]
    exact regular e j rows (grad E) (gd e j W) w ((esm _ _ _ 1).differentiable (by simp)) l x (denom_ne e j x) hit reg sub)
  have inj:Function.Injective (lift e j) := fun x y eq=>(source_lift e j x).symm.trans ((congrArg source eq).trans (source_lift e j y))
  simpa only [Finset.card_image_of_injective _ inj] using bound

theorem compact_cap (T:RootBound m) [Fintype I] [Fintype J] (e:Fin m→Bool) (j:Fin m→Fin d) (P:J→ParamPoly I (d+m)) :
    ∃K,∀q,IsCompact (Z e j P q)→PieceCover K (Z e j P q) := by
  let H:=∑i,(P i)^2
  obtain ⟨K,cap⟩:=grad_cap T e j H
  refine ⟨K,fun q cp=>cover_of_components ?_⟩
  let W:=specialise q H
  let E:=energyM e j W
  let F:=fun i=>energyM e j (specialise q (P i))
  have expand (x:Space d):E x=∑i,(F i x)^2 := by simp only [E,F,W,H,energyM,map_sum,map_pow]
  have pos (x:Space d):0≤E x := expand x ▸ Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have eq : Z e j P q={x|E x=0} := by
    ext x;change (∀i,F i x=0) ↔ E x=0;rw [expand];constructor
    · intro h;simp [h]
    intro hz i
    have le:(F i x)^2≤0 := hz ▸ Finset.single_le_sum (fun k _=>sq_nonneg (F k x)) (Finset.mem_univ i)
    nlinarith [sq_nonneg (F i x)]
  rw [eq] at cp ⊢
  exact component_of_regular E ((esm _ _ _ 1).differentiable (by simp)) (gd e j W) (cap q) pos cp
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
