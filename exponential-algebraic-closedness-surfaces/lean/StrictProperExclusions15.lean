module
public import StrictProperRank15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n:ℕ}

theorem separate_variety {X B:Set (Vec a)} (closed:ClosedPrime X) (point:∃b∈B,b∉X) :
    ∃P:MvPolynomial (Fin a) ℂ, (∀x∈X,eval x P=0) ∧ P∉coordIdeal B := by
  obtain ⟨b,mem,bad⟩:=point
  have neg:=mt (closed.2.1 b) bad
  push_neg at neg
  obtain ⟨f,hf,van,nz⟩:=neg
  obtain ⟨P,eq⟩:=as_polynomial hf
  exact ⟨P,fun x m=>(eq x).symm.trans (van x m),fun no=>nz ((eq b).trans (no b mem))⟩

theorem proper_subvariety_degree {X Y:Set (Vec n)} (xp:ClosedPrime X) (yp:ClosedPrime Y) (small:X⊂Y) :
    trdeg ℂ (CoordRing X)<trdeg ℂ (CoordRing Y) := by
  letI : (coordIdeal X).IsPrime:=coordPrime X xp
  letI : (coordIdeal Y).IsPrime:=coordPrime Y yp
  letI : Algebra.FiniteType ℂ (CoordRing Y):=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  have incl:coordIdeal Y≤coordIdeal X:=fun _ van x hx=>van x (small.le hx)
  let f:=Ideal.Quotient.factorₐ ℂ incl
  apply proper_quotient_rank f (Ideal.Quotient.factor_surjective incl)
  obtain ⟨P,xz,yn⟩:=separate_variety xp (exists_of_ssubset small)
  intro inj
  apply yn; apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply inj
  change Ideal.Quotient.mk (coordIdeal X) P=f 0
  rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr xz

theorem baseSlot_poly (B:Set (Vec a)) (τ:CoordRing B→ₐ[ℂ]ℂ) (P:MvPolynomial (Fin a) ℂ) :
    τ (Ideal.Quotient.mk (coordIdeal B) P)=eval (baseSlot B τ) P := by
  have e:τ.comp (Ideal.Quotient.mkₐ ℂ (coordIdeal B))=aeval (baseSlot B τ) := by ext i;simp [baseSlot,variableAt]
  exact DFunLike.congr_fun e P

theorem hull_subset {Z Y:Set (Vec (a+n))} (sub:Z⊆Y) :
    affineBase (a:=a) (n:=n) Z⊆affineBase (a:=a) (n:=n) Y :=
  fun b mem f pol van=>mem f pol (fun x hx=>van x (image_mono sub hx))

theorem absent_on_open {Z Y:Set (Vec (a+n))} (zp:ClosedPrime Z) (sub:Z⊆Y)
    (different:affineBase (a:=a) (n:=n) Z≠affineBase (a:=a) (n:=n) Y) :
    let B:=affineBase (a:=a) (n:=n) Y
    ∃h:CoordRing B,h≠0 ∧∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0 →baseFibre Z (baseSlot B τ)=∅ := by
  let B:=affineBase (a:=a) (n:=n) Y
  have ss:affineBase Z ⊂ B:=(hull_subset sub).lt_of_ne different
  obtain ⟨P,van,away⟩:=separate_variety (base_hull_prime Z zp) (exists_of_ssubset ss)
  refine ⟨Ideal.Quotient.mk _ P,fun e=>away (Ideal.Quotient.eq_zero_iff_mem.mp e),fun τ live=>?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro y mem
  have hit:firstBlock (Fin.append (baseSlot B τ) y)∈affineBase (a:=a) (n:=n) Z:=projects_hull Z _ mem
  have e:firstBlock (Fin.append (baseSlot B τ) y)=baseSlot B τ:=funext (Fin.append_left _ _)
  exact live ((baseSlot_poly B τ P).trans (van _ (e ▸ hit)))
end EAC.ResultI.Return14
end
