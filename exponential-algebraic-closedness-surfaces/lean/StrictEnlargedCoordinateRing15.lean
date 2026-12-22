module
public import StrictWeightedEnlarged15
@[expose] public section
noncomputable section
open Set Filter Topology Cardinal MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15
open Hol Return14
variable {n h d:ℕ}
def tensor (S:Set (Vec n)) (h:ℕ):MvPolynomial (Fin (n+h)) ℂ→ₐ[ℂ]MvPolynomial (Fin h) (CoordRing S):=
  aeval (Fin.append (fun i:Fin n=>C (variableAt S i)) (fun j:Fin h=>X j))
theorem tensor_shuffle (S:Set (Vec n)) (P:MvPolynomial (Fin (n+h)) ℂ):
    tensor S h P=map (Ideal.Quotient.mk (coordIdeal S)) (shuffle P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>simp [tensor,shuffle]; rfl
  | add P Q p q=>simp only [tensor,shuffle,map_add] at *;rw [p,q]
  | mul_X P j e=>
    simp only [tensor,shuffle,map_mul,aeval_X] at *
    rw [e];congr 1
    cases j using Fin.addCases <;> simp [variableAt]

theorem tensor_surj (S:Set (Vec n)):Function.Surjective (tensor S h):=by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c=>
    obtain ⟨Q,rfl⟩:=Ideal.Quotient.mk_surjective c
    refine ⟨rename (Fin.castAdd h) Q,?_⟩
    induction Q using MvPolynomial.induction_on with
    | C c=>simp [tensor];rfl
    | add P Q p q=>simp only [map_add,p,q]
    | mul_X Q i e=>simp only [map_mul,e,rename_X];simp [tensor,variableAt]
  | add P Q e f=>obtain ⟨A,rfl⟩:=e;obtain ⟨B,rfl⟩:=f;exact ⟨_,map_add _ A B⟩
  | mul_X P j e=>obtain ⟨A,rfl⟩:=e;exact ⟨A*X (Fin.natAdd n j),by simp [tensor]⟩

theorem tensor_kernel (S:Set (Vec n)):
    coordIdeal (productBase S h)=RingHom.ker (tensor S h).toRingHom:=by
  ext P
  change (∀x∈productBase S h,eval x P=0) ↔ tensor S h P=0
  rw [tensor_shuffle]
  constructor
  · intro vanish
    have rm (s:Vec n) (mem:s∈S):map (eval s) (shuffle P)=0:=by
      apply MvPolynomial.funext;intro y;rw [map_zero,eval_map,shuffle_eval]
      exact vanish _ (show firstBlock (Fin.append s y)∈S by rwa [first_append])
    ext m;rw [coeff_map];change Ideal.Quotient.mk _ _=0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro s hs
    have e:=congrArg (fun Q:MvPolynomial (Fin h) ℂ=>Q.coeff m) (rm s hs)
    change (map (eval s) (shuffle P)).coeff m=0 at e
    simpa only [coeff_map] using e
  · intro van x hx
    let u:=firstBlock (n:=h) x
    let y:Vec h:=fun j=>x (Fin.natAdd n j)
    have he:=congrArg (eval₂Hom (atPoint S u hx).toRingHom y) van
    have sam:(atPoint S u hx).toRingHom.comp (Ideal.Quotient.mk (coordIdeal S))=eval u:=by
      apply RingHom.ext;intro Q;change aeval u Q=eval u Q;rw [aeval_eq_eval]
    simp only [coe_eval₂Hom,eval₂_map,sam,shuffle_eval,map_zero] at he
    exact (show Fin.append u y=x from Fin.append_castAdd_natAdd) ▸ he

theorem product_ring (S:Set (Vec n)) : Nonempty (CoordRing (productBase S h) ≃ₐ[ℂ] MvPolynomial (Fin h) (CoordRing S)) :=
  ⟨(Ideal.quotientEquivAlgOfEq ℂ (tensor_kernel S)).trans (Ideal.quotientKerAlgEquivOfSurjective (f:=tensor S h) (tensor_surj S))⟩

theorem lower_degree (S:Set (Vec n)) (lo:AtLeast S id d):(d:Cardinal)≤trdeg ℂ (CoordRing S):=by
  obtain ⟨t,dom⟩:=lo
  have ind:AlgebraicIndependent ℂ (fun j=>variableAt S (t j)):=by
    apply algebraicIndependent_iff.mpr;intro P e;apply MvPolynomial.funext;intro x;rw [map_zero]
    apply dom _ (poly_eval P) _ x
    intro s hs
    have val:=congrArg (atPoint S s hs) e
    change eval (fun i=>s (t i)) P=0
    simpa only [MvPolynomial.comp_aeval_apply,atPoint_var,aeval_eq_eval,map_zero] using val
  simpa using ind.cardinalMk_le_trdeg
end EAC.ResultI.StrictCone.Freeze15
end
