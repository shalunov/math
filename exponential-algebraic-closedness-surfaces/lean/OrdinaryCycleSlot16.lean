module
public import WeightedThirdLevi15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15
variable {n:ℕ}
private def rot : Slots3 n ≃ Slots3 n:=
  ⟨fun ⟨a,k,i⟩=>(i,a,k),fun ⟨a,k,i⟩=>(k,i,a),fun ⟨_,_,_⟩=>rfl,fun ⟨_,_,_⟩=>rfl⟩
/-- Stokes for a genuine smooth closed coefficient two-form in one slot of
the actual complex three-dimensional algebraic cycle. Neither exact potentials
nor nonsingularity are required; closure of its cyclic derivative suffices. -/
theorem closed_slot (t:Bool){S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 4)
    {π:Vec n→Vec 3}(cl:CycleClosed S π)(q:Fin 3→Normal14.BP n)
    (form:Fin n→Fin n→Vec n→ℂ)(ws:∀k a,Smooth (form k a))
    (curl:∀i k a y,derivSlot t i (form k a) y+derivSlot t k (form a i) y+derivSlot t a (form i k) y=0)
    (f:Vec n→ℂ)(fs:Smooth f)(fc:HasCompactSupport f):
    (∑a,∑k,∑i,cycleSlot t S π (fun _:Fin 1=>X a) q i k (fun y=>derivSlot t i f y*form k a y))=0:=by
  let D:=derivSlot (n:=n) t
  let L:=fun (a k i:Fin n)=>cycleSlot t S π (fun _:Fin 1=>X a) q i k
  let H:=fun i k a y=>f y*D i (form k a) y
  let F:=fun i k a y=>D i f y*form k a y
  have hs i k a:Smooth (H i k a):=fs.mul (derivSlot_smooth t i (ws k a))
  have hc i k a:HasCompactSupport (H i k a):=fc.mul_right
  have cs i k a:Smooth (F i k a):=(derivSlot_smooth t i fs).mul (ws k a)
  have cc i k a:HasCompactSupport (F i k a):=(derivSlot_compact t i fc).mul_right
  have add (a k i)(g h:Vec n→ℂ)(sg:Smooth g)(sh:Smooth h)(cg:HasCompactSupport g)(ch:HasCompactSupport h):
      L a k i (fun y=>g y+h y)=L a k i g+L a k i h:=cycleSlot_add t S pr up π _ q i k sg sh cg ch
  have cyc (a k i)(g):L a k i g=L k i a g:=by
    calc _= -L a i k g:=cycleSlot_alt t S π _ q k i g
         _=L k i a g:=by rw [show L a i k g= -L k i a g from triSlot_flip t S π q a i k g,neg_neg]
  let C:Slots3 n→ℂ:=fun ⟨a,k,i⟩=>L a k i (H i k a)
  have ident (a k i):
      C (a,k,i)+C (i,a,k)+C (k,i,a)=0:=by
    change L a k i _+L i a k _+L k i a _=0
    rw [cyc i a k (H k a i),←cyc a k i (H a i k)]
    rw [←add _ _ _ _ _ (hs ..) (hs ..) (hc ..) (hc ..),
      ←add _ _ _ _ _ ((hs ..).add (hs ..)) (hs ..) ((hc ..).add (hc ..)) (hc ..)]
    have z:(fun y=>H i k a y+H k a i y+H a i k y)=fun _=>0:=by
      funext y;dsimp only [H,D];rw [←mul_add,←mul_add,curl,mul_zero]
    rw [z];cases t <;>apply cycleCoeff_zero
  have az:(∑s,C s)=0:=by
    have a:∑s,C (rot s)=∑s,C s:=Equiv.sum_comp rot C
    have b:∑s,C (rot.symm s)=∑s,C s:=Equiv.sum_comp rot.symm C
    have e:(∑s,(C s+C (rot s)+C (rot.symm s)))=0:=Finset.sum_eq_zero fun ⟨_,_,_⟩ _=>ident ..
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,a,b] at e;linear_combination e/3
  have total (a k):(∑i,L a k i (F i k a))+(∑i,L a k i (H i k a))=0:=by
    have eq:=cycleSlot_closed t cl (fun _:Fin 1=>X a) q k (fs.mul (ws k a)) (fc.mul_right)
    change (∑i,L a k i (derivSlot t i (fun y=>f y*form k a y)))=0 at eq
    simp_rw [derivSlot_mul t _ fs (ws k a)] at eq
    have e i:L a k i (fun y=>derivSlot t i f y*form k a y+f y*derivSlot t i (form k a) y)=_:=add a k i (F i k a) (H i k a) (cs ..) (hs ..) (cc ..) (hc ..)
    simpa only [e,Finset.sum_add_distrib] using eq
  have en:(∑a,∑k,((∑i,L a k i (F i k a))+(∑i,L a k i (H i k a))))=0:=by simp only [total,Finset.sum_const_zero]
  have ce:(∑a,∑k,∑i,L a k i (H i k a))=0:=by simpa only [C,Fintype.sum_prod_type] using az
  simpa only [Finset.sum_add_distrib,ce,add_zero] using en
end EAC.ResultI.StrictCone.Newton16
end
