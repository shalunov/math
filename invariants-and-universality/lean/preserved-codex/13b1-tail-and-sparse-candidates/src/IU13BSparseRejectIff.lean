import IU13BSparseReject

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


theorem blocks_iff [Countable V.obj] (sys : System V P L T D φ ψ)
    (pair : Pairing V H) : Blocks sys A H ↔ ¬AtOne sys A := by
  refine ⟨?_,fun h => blocks sys h _ pair⟩
  rintro bad ⟨Q,R,J,c,d,k,f,h,G,g,t,B,W,top,s,v,tr⟩
  obtain ⟨a,S,i,j,k₀,b,t₀,B₀,W₀,y,l,w,agree⟩ := one_event sys k (Cross.graph _) g top s v
  let N := Cross.graph (cut_order sys.iter.orderOn k₀)
  obtain ⟨f₀,o⟩ := base_graph N Q R
  obtain ⟨u,e⟩ := evaluator N H V.empty (V.succ V.one) V.empty
  have a₀ : InhabitedTrace N f₀ A := by
    refine ⟨_,b,t₀,B₀,W₀,y,l,w,?_⟩
    intro x z hx hz a'
    obtain ⟨p,m,q⟩ := (o b _ _ hx hz).mp a'
    exact (agree _ hx).symm.trans (tr x z hx hz ((h g x z hx hz).mpr ⟨_,m.1,q⟩))
  obtain ⟨r,p,rel,n⟩ := (survival N pair e).mp a₀
  exact n (bad _ _ c d _ _ i j k₀ f₀ u p r o e rel)

end IU13B1.Sparse
