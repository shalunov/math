module
public import StrictEnlargedCoordinateRing15
@[expose] public section
noncomputable section
open Set Filter Topology Cardinal MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15
open Hol Return14 StrictInitial
variable {n h d:ℕ} {V W:Set (Point n)} {R:Point n→Prop}

def mixedSlot (H:Rows h n) (p:Point n):Vec (n+h):=Fin.append p.1 (monMap H p.2)
def actualBase (V:Set (Point n)) (H:Rows h n):=hull (mixedSlot H '' V)
theorem slot_regular (H:Rows h n) (i:Fin (n+h)):RegularFn (fun p=>mixedSlot H p i):=by
  cases i using Fin.addCases with
  | left i=>simpa only [mixedSlot,Fin.append_left] using (show RegularFn (fun p:Point n=>p.1 i) from
      ⟨_,_,Poly.x (.inl i),Poly.c 1,fun _ _=>⟨one_ne_zero,mul_one _⟩⟩)
  | right i=>
    obtain ⟨a,b,pa,pb,eq⟩:=clear_pair H (Poly.x (Sum.inr i : Coord h))
    refine ⟨a,b,pa,pb,fun p hp=>?_⟩
    simpa only [mixedSlot,Fin.append_right,coords,pairMap,Sum.elim_inr] using eq p hp
theorem mixed_prime (hc:ClosedG V) (hi:Irred V) (H:Rows h n):ClosedPrime (actualBase V H):=by
  apply hull_prime (hi.1.image _)
  intro f g pf pg van
  obtain ⟨F,A,pF,_,eqF⟩:=regular_poly (slot_regular H) pf
  obtain ⟨G,B,pG,_,eqG⟩:=regular_poly (slot_regular H) pg
  have zero (p:Point n) (vp:p∈V):F (coords p)*G (coords p)=0:=by
    rw [←(eqF p (hc.1 p vp)).2,←(eqG p (hc.1 p vp)).2]
    have hit:=van _ ⟨p,vp,rfl⟩
    linear_combination (A (coords p)*B (coords p))*hit
  rcases hi.2 _ _ pF pG zero with l|r
  · left;rintro _ ⟨p,vp,rfl⟩;exact (mul_eq_zero.mp ((eqF p (hc.1 p vp)).2.trans (l p vp))).resolve_right (eqF p (hc.1 p vp)).1
  · right;rintro _ ⟨p,vp,rfl⟩;exact (mul_eq_zero.mp ((eqG p (hc.1 p vp)).2.trans (r p vp))).resolve_right (eqG p (hc.1 p vp)).1

theorem mixed_respects (H:Rows h n):actualBase V H⊆productBase (addClosure V) h:=by
  intro x hx f pf van
  apply hx (f ∘ firstBlock) (pf.comp _ (fun i=>Poly.x (i.castAdd h)))
  rintro _ ⟨p,vp,rfl⟩
  simpa only [Function.comp_apply,mixedSlot,first_append] using van p vp

theorem mixed_rank (H:Rows h n) (lo:AtLeast V (joint H) d):AtLeast (actualBase V H) id d:=by
  obtain ⟨u,dom⟩:=lo
  let v:=u.trans finSumFinEquiv.toEmbedding
  refine ⟨v,?_⟩
  intro f pf van y
  apply dom f pf _ y
  intro p vp
  have e:(fun i=>mixedSlot H p (v i))=(fun i=>joint H p (u i)):=by
    funext i;change Fin.append _ _ (finSumFinEquiv (u i))=Sum.elim _ _ (u i)
    cases u i <;> simp [Fin.append]
  change f (fun i=>joint H p (u i))=0
  rw [←e]
  exact van _ (subset_hull _ ⟨p,vp,rfl⟩)

theorem exact_product_of_rank (surf:Surface V) (H:Rows h n) (lo:AtLeast V (joint H) (h+2)):
    actualBase V H=productBase (addClosure V) h:=by
  let S:=addClosure V
  let B:=actualBase V H
  let P:=productBase S h
  have sp:ClosedPrime S:=Pivot15.additive_prime surf.1.2.1
  have bp:ClosedPrime B:=mixed_prime surf.1.1 surf.1.2.1 H
  have sub:B⊆P:=mixed_respects H
  apply Set.Subset.antisymm sub
  by_contra! bad
  have incl:coordIdeal P≤coordIdeal B:=fun q v x hx=>v x (sub hx)
  let g:=Ideal.Quotient.factorₐ ℂ incl
  have ni:¬Function.Injective g:=by
    obtain ⟨x,hx,bx⟩:=Set.not_subset.mp bad
    obtain ⟨Q,qB,qP⟩:=separate_variety bp ⟨x,hx,bx⟩
    intro inj;apply qP;apply Ideal.Quotient.eq_zero_iff_mem.mp;apply inj
    rw [map_zero];exact Ideal.Quotient.eq_zero_iff_mem.mpr qB
  letI : (coordIdeal S).IsPrime:=coordPrime S sp
  letI : (coordIdeal B).IsPrime:=coordPrime B bp
  letI : Algebra.FiniteType ℂ (CoordRing S):=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal S)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  let T:=MvPolynomial (Fin h) (CoordRing S)
  obtain ⟨e⟩:=product_ring (h:=h) S
  let η:T→ₐ[ℂ]CoordRing B:=g.comp e.symm.toAlgHom
  have sur:Function.Surjective η:=(Ideal.Quotient.factor_surjective incl).comp e.symm.surjective
  have low:=proper_quotient_rank η sur (fun inj=>ni (fun a b eq=>e.injective (inj (a₁:=e a) (a₂:=e b) (by simpa [η] using eq))))
  have hi:trdeg ℂ T≤(h+2:ℕ):=by
    change trdeg ℂ (MvPolynomial (Fin h) (CoordRing S))≤_
    rw [←trdeg_add_eq ℂ (CoordRing S),MvPolynomial.trdeg_of_isDomain,lift_id,mk_fin]
    have k:=coordinate_degree S sp (Pivot15.additive_upper surf.2.2.2)
    simpa [add_comm] using add_le_add_right k (h:Cardinal)
  exact (low.trans_le hi).not_ge (lower_degree B (mixed_rank H lo))

/-- Exact product for the true physical projection of V, not the
exponential graph: the H-rank hypothesis is checked on the actual
complex fixed fiber W supplied by FiberModel. -/
theorem exact_product (surf:Surface V) (model:FiberModel V R W) (H:Rows h n) (lo:CharDim W H h):
    actualBase V H=productBase (addClosure V) h:=
  exact_product_of_rank surf H ((model.ranks h H h).mp lo)

end EAC.ResultI.StrictCone.Freeze15
end
