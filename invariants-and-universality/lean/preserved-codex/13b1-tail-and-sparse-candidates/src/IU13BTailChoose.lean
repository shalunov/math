import IU13BTailListed

namespace IU13B1.Tail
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


open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {π τ : V.obj}

/-- Locate a countable ground reader whose master actually belongs to the
specified generic. In particular, it does not move the fixed earlier filter. -/
theorem choose (sys : System V P L T D φ ψ) (i : V.mem d V.omegaTwo) (t : Cut V P d J)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn t)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn t)) G)
    (hp : p ∈ G) (τ : V.obj) :
    ∃ A b π d r v X Y Z n q, q ∈ G ∧ Refines (internalOrder (cut_order sys.iter.orderOn t)) q p ∧
      Reader M A b π τ d r v ∧ Masks V M.carrier M.edges V.empty b π X Y Z ∧
      V.mem n V.omega ∧ V.app b n = p ∧
      ∀ {F}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn t)) F,
        let I := Stream V b F
        (q ∈ F → OnTrace V π d r X Y n I) ∧ (OnTrace V π d r X Y n I → p ∈ F) ∧
        (OnTrace V π d r X Y n I → ∀ j, V.mem j V.omega →
          (g.mem (check M g j) (g.name τ) ↔ Scan V π v I j)) := by
  obtain ⟨U,u⟩ := Cross.digits M V.omega τ
  obtain ⟨_,_,S,s⟩ := Reading.schedule V M.carrier M.edges U
  obtain ⟨k,j,A,c,x,y,z,test,m⟩ := listed sys i t M h s.2.2.1 p
  obtain ⟨b,b₀,b₁⟩ := onto_of_small c ⟨_,x⟩
  obtain ⟨π,d',r,v,w⟩ := reader M u s z b₀ b₁
  obtain ⟨X,Y,Z,a⟩ := masks w.grid b₀ M.carrier M.edges V.empty
  obtain ⟨n,l,e⟩ := b₁ p x
  obtain ⟨q,lq,rk,rp⟩ := h.directed k j p hp
  refine ⟨A,b,π,d',r,v,X,Y,Z,n,q,lq,rp,w,a,l,e,?_⟩
  intro F g I
  have b' : OnTrace V π d' r X Y n I ↔ p ∈ F ∧ Hits V M.carrier M.edges A F :=
    and_congr (show n ∈ I ↔ p ∈ F from ⟨fun f => e ▸ f.2,fun f => ⟨l,e.symm ▸ f⟩⟩)
      (true_test w a y test g)
  exact ⟨fun f => b'.mpr ⟨g.weaker _ f _ rp,master_hits M m g (g.weaker _ f _ rk)⟩,
    fun f => (b'.mp f).1,fun f => w.digit g ((w.test _).mpr (b'.mp f).2)⟩

end IU13B1.Tail
