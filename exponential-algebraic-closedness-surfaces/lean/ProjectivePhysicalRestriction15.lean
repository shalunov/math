module
public import ProjectiveTimeChange15
public import ProjectiveGaussContact15
@[expose] public section
noncomputable section
open Set Polynomial Algebra
open scoped Classical
namespace EAC.ResultI.Pivot15.Gauss
open Return14 Weighted15
variable {D:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] {n m:ℕ}
set_option maxHeartbeats 1500000
def physicalWeights (j:Fin m→Fin n) (k l:ℕ) (i:Fin n):ℕ:=if i∈range j then k else l

theorem lifted_fast (π:D) (l:ℕ) (c:D) (v:FractionRing D)
    (eq:algebraMap D (FractionRing D) c=(algebraMap D _ π)^l*v):
    includePoly (C c*X^l)=time π^l*fieldCoeffs v:=by
  rw [map_mul,map_pow,include_C,eq,map_mul,map_pow]
  simp only [time,map_mul,include_C,mul_pow]
  ring

private theorem linear_map {R L:Type} [CommRing R] [CommRing L] [Algebra ℂ R] [Algebra ℂ L]
    (f:R→ₐ[ℂ]L) (U:Rows n n) (v:Fin n→R) (i:Fin n):
    f (linearRows U v i)=linearRows U (f∘v) i:=by
  change f (∑j,(U i j:R)*v j)=∑j,(U i j:L)*f (v j)
  simp

theorem physical_restrict (Y:Set (Vec n)) (f:CoordRing Y→ₐ[ℂ]FractionRing D) (fi:Function.Injective f)
    (U:Rows n n) (mark:Fin m→Fin n) (k l:ℕ) (π:D) (nz:π≠0) (c:Fin n→D) (d:Fin m→D)
    (fast:∀i,algebraMap D (FractionRing D) (c i)=(algebraMap D _ π)^l*f (variableAt Y i))
    (slow:∀j,algebraMap D (FractionRing D) (d j)=(algebraMap D _ π)^k*linearRows U (f∘variableAt Y) (mark j)):
    let w:=weights n m k l
    let e:=Fin.append c d
    let A:=chart π w e
    let t:=gen π w e 0
    let v:=changeTime f π∘physicalCoordinates Y U (physicalWeights mark k l)
    let z:Fin n→A:=fun i=>gen π w e (i.castAdd m).succ
    Function.Injective (changeTime f π) ∧ ∃h:ScaledChart ℂ v→ₐ[ℂ]A,Function.Injective h ∧
      h (chartGen v none)=t ∧ (∀j,h (chartGen v (some (mark j)))=gen π w e (j.natAdd n).succ) ∧
      (∀i,i∉range mark→h (chartGen v (some i))=linearRows U z i):=by
  let w:=weights n m k l;let e:=Fin.append c d;let A:=chart π w e
  let g:A→ₐ[ℂ]Upper D:=includePoly.comp A.val
  have gi:Function.Injective g:=includePoly_inj.comp Subtype.val_injective
  let v:=changeTime f π∘physicalCoordinates Y U (physicalWeights mark k l)
  let x:=f∘variableAt Y
  let z (i:Fin n):A:=gen π w e (i.castAdd m).succ
  let t:A:=gen π w e 0
  have zero:g t=v none:=(changeTime_X f π).symm
  have phys (i):v (some i)=time π^(physicalWeights mark k l i)*fieldCoeffs (linearRows U x i):=by
    change changeTime f π (X^_*C _)=_
    rw [map_mul,map_pow,changeTime_X,changeTime_C]
    congr 2
    change f (∑j,algebraMap ℂ _ ((U i j):ℂ)*variableAt Y j)=∑j,(U i j:FractionRing D)*x j
    simp [x]
  have fv (i):g (z i)=time π^l*fieldCoeffs (x i):=by
    change includePoly (C (e (i.castAdd m))*X^(w (i.castAdd m)))=_
    simpa only [e,w,weights,Fin.append_left] using lifted_fast π l (c i) (x i) (fast i)
  have sv (j):g (gen π w e (j.natAdd n).succ)=v (some (mark j)):=by
    rw [phys,show physicalWeights mark k l (mark j)=k by simp [physicalWeights]]
    change includePoly (C (e (j.natAdd n))*X^(w (j.natAdd n)))=_
    simpa only [e,w,weights,Fin.append_right] using lifted_fast π k (d j) _ (slow j)
  have lv (i) (hi:i∉range mark):g (linearRows U z i)=v (some i):=by
    rw [phys,show physicalWeights mark k l i=l by simp [physicalWeights,hi],linear_map,linear_map]
    change (∑j,(U i j:Upper D)*g (z j))=time π^l*∑j,(U i j:Upper D)*fieldCoeffs (x j)
    simp only [fv,Finset.mul_sum,mul_left_comm]
  let q:Option (Fin n)→A:=fun j=>j.elim t fun i=>if h:i∈range mark then gen π w e ((Classical.choose h).natAdd n).succ else linearRows U z i
  have eq:∀j,g (q j)=v j:=by
    intro j;cases j with
    | none=>exact zero
    | some i=>
      by_cases hit:i∈range mark
      · have e':mark (Classical.choose hit)=i:=Classical.choose_spec hit
        simpa only [q,Option.elim_some,dif_pos hit,e'] using (sv (Classical.choose hit))
      · simpa only [q,Option.elim_some,dif_neg hit] using lv i hit
  obtain ⟨h,hi,hq⟩:=lift_chart g gi q v eq
  refine ⟨changeTime_inj f fi π nz,h,hi,hq none,fun j=>?_,fun i mem=>?_⟩
  · apply gi;rw [hq,eq,sv]
  · change h (chartGen v (some i))=linearRows U z i
    apply gi;rw [hq,eq,lv i mem]
end EAC.ResultI.Pivot15.Gauss
end
