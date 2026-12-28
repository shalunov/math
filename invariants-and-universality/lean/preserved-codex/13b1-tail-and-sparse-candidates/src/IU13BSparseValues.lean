import IU13BSparseImage

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

theorem yes_value (h : Local M C E D G) (w : Visible ι I G)
    (m : p ∈ G) (l : Affirms M E D p a b) :
    N.mem (interpret N I (ι.j a)) (interpret N I (ι.j b)) := by
  obtain ⟨v,t,R,u,k⟩ := l
  refine (visible_members w _ _).mpr ⟨v,h.read m t,Eq.symm (equal_values ?_ (link w m u))⟩
  intro x y eq
  obtain ⟨p,i,a,b,s,rfl,rfl⟩ := link_origin w eq
  have z := h.order.1 _ (h.valid _ i)
  exact answer h w i (s.elim (fun f => (k p a b z f).1) (fun f => (k p b a z f).2))

theorem no_value (h : Local M C E D G) (w : Visible ι I G)
    (m : p ∈ G) (l : Opposes M E D p a b) :
    ¬N.mem (interpret N I (ι.j a)) (interpret N I (ι.j b)) := by
  intro v
  obtain ⟨R,k,z⟩ := l
  obtain ⟨x,⟨t,i,s⟩,eq⟩ := (visible_members w _ _).mp v
  obtain ⟨q,j,r,o⟩ := h.dir _ m _ i
  have step (p a b) (u : p ∈ G) (f : BinaryNames.Row M R p a b) :
      Break N I (ι.j R) (ι.j a) (ι.j b) ∨ Break N I (ι.j R) (ι.j b) (ι.j a) := by
    obtain ⟨_,m,e⟩ := h.hit u (k p a b (h.order.1 _ (h.valid _ u)) f)
    exact e.imp (except h w m) (except h w m)
  refine unequal_values ?_ (link w j (z q x r ⟨t,o,s⟩)) eq.symm
  intro x y g
  obtain ⟨p,u,a,b,f,rfl,rfl⟩ := link_origin w g
  exact f.elim (step _ _ _ u) (fun e => (step _ _ _ u e).symm)

theorem signed_value (h : Local M C E D G) (w : Visible ι I G)
    (m : p ∈ G) {yes : Bool} (l : Assertion M yes E D p a b) :
    sign yes (N.mem (interpret N I (ι.j a)) (interpret N I (ι.j b))) := by
  cases yes
  · exact no_value h w m l
  exact yes_value h w m l

end IU13B1.Sparse
