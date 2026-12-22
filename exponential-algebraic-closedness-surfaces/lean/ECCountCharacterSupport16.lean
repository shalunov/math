module
public import ECCountSourcedCurrent16
@[expose] public section
noncomputable section
open Set Complex Filter Finset
open scoped Classical Matrix
namespace EAC.ResultI.Weighted15.Block16
variable {n k m:ℕ}
def weightChar (r:Row n):Multiplicative (Vec n) →* ℂ where
  toFun v:=Complex.exp (lin r v.toAdd)
  map_one':=by simp [lin]
  map_mul' x y:=by simp [lin,mul_add,Finset.sum_add_distrib,Complex.exp_add]
theorem weightChar_inj:Function.Injective (weightChar (n:=n)):=by
  intro a b h; funext j
  have eq:=DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single j (1:ℂ)))
  change Complex.exp (lin a (Pi.single j 1))=Complex.exp (lin b (Pi.single j 1)) at eq
  have val (v:Row n):lin v (Pi.single j 1)= (v j:ℂ):=by
    unfold lin; rw [Finset.sum_eq_single j] <;> simp_all
  rw [val,val] at eq
  have realEq:Real.exp (a j)=Real.exp (b j):=by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_exp,Complex.ofReal_intCast] using eq
  exact_mod_cast Real.exp_injective realEq
theorem rows_detect {I J:Type}[Fintype I][Fintype J](a:I→Row n)(b:J→Row n)
    (ai:Function.Injective a)(u:I→ℂ)(v:J→ℂ)
    (eq:∀y:Vec n,(∑i,u i*Complex.exp (lin (a i) y))=∑j,v j*Complex.exp (lin (b j) y))
    (i:I)(ne:u i≠0):a i∈Set.range b:=by
  classical
  let L:=Finsupp.linearCombination ℂ (fun r:Row n=>(weightChar r:Multiplicative (Vec n)→ℂ))
  have inj:Function.Injective L:=(linearIndependent_monoidHom (Multiplicative (Vec n)) ℂ).comp _ weightChar_inj
  have sums:(∑i,Finsupp.single (a i) (u i))=∑j,Finsupp.single (b j) (v j):=by
    apply inj; ext y
    simpa [L,Finsupp.linearCombination_single,weightChar,Finset.sum_apply] using eq y.toAdd
  by_contra h
  have y:=DFunLike.congr_fun sums (a i)
  simpa [Finsupp.finsetSum_apply,Finsupp.single_apply,ai.eq_iff,
    show ∀j,b j≠a i from fun j eq=>h ⟨j,eq⟩,ne] using y
end EAC.ResultI.Weighted15.Block16
end
