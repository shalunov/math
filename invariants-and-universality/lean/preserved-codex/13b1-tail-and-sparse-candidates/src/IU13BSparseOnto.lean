import IU13BSparseIso

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


theorem onto_generic (e : Inclusion V M) (o : Function.Surjective e.j) (w' : Stock M)
    (z : Generic (tripleOrder w) G) :
    Generic (tripleOrder w') (projected e G) := by
  obtain ⟨L⟩ := triple_presentation w
  obtain ⟨N⟩ := triple_presentation w'
  apply meets_generic N
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ ⟨p,h,rfl⟩
    exact (N.valid _).mpr (triple_up e w' (z.valid _ h))
  · obtain ⟨p,h⟩ := z.nonempty
    exact ⟨_,p,h,rfl⟩
  · rintro _ x ⟨p,h,rfl⟩ _ d
    obtain ⟨q,rfl⟩ := o x
    exact ⟨_,z.weaker _ h _ ((onto_step e o w w' _ _).mpr ((N.edge _ _).mp d)),rfl⟩
  · rintro _ _ ⟨p,h,rfl⟩ ⟨q,k,rfl⟩
    obtain ⟨r,u,v,b⟩ := z.directed p h q k
    exact ⟨_,⟨r,u,rfl⟩,(N.edge _ _).mpr ((onto_step e o w w' _ _).mp v),
      (N.edge _ _).mpr ((onto_step e o w w' _ _).mp b)⟩
  intro D d
  obtain ⟨A,rfl⟩ := o D
  have v : DenseOn V L.carrier L.edges A := by
    refine ⟨fun _ h => (L.valid _).mpr ((onto_valid e o w w' _).mpr
      ((N.valid _).mp (d.1 _ ((e.mem _ _).mpr h)))),?_⟩
    intro p h
    obtain ⟨x,i,j⟩ := d.2 _ ((N.valid _).mpr (triple_up e w' ((L.valid _).mp h)))
    obtain ⟨q,rfl⟩ := o x
    exact ⟨q,(e.mem _ _).mp i,(L.edge _ _).mpr
      ((onto_step e o w w' _ _).mpr ((N.edge _ _).mp j))⟩
  obtain ⟨q,i,j⟩ := (to_meets L z).meets _ v
  exact ⟨_,(e.mem _ _).mpr i,q,j,rfl⟩

end IU13B1.Sparse
