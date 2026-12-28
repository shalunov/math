import IU13BSparseSpread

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

variable (s : Cross.Stage V P L T D Q R V.empty)
variable (m : Mounted s X Y U H)

include m in
theorem root_spread [Countable V.obj] (l : Cut V P a J) (h : V.mem V.empty a) :
    Spread V J L := by
  obtain ⟨B,c,_,u⟩ := change_slot s m (blank_at s.it s.right)
  obtain ⟨x,hx,n⟩ := outside_small c
  obtain ⟨A,i⟩ := V.cartesian (C V) (C V)
  obtain ⟨Y,e⟩ := marks Q R A J
  obtain ⟨N,t⟩ := V.relate (C V) J (push x (V.env Y))
    (fun s => ∃ z, z = V.ordered (s 2) (s 0) ∧ V.atPair (s 3) z (s 1)) (by int16410)
  have exp (y p) (k : V.mem y (C V)) (v : V.mem p J) :
      V.atPair N y p ↔ Mark V Q R p (V.ordered x y) := by
    refine (t.2 _ _ k v).trans (Iff.trans ?_ (e.2 _ _ ((i _).mpr ⟨x,y,hx,k,rfl⟩) v))
    change (∃ z, z = V.ordered x y ∧ V.atPair Y z p) ↔ _
    exact ⟨fun ⟨z,b,f⟩ => b ▸ f,fun f => ⟨_,rfl,f⟩⟩
  apply spread_from (cut_order s.it.orderOn l) (show V.Rel (C V) J N
    (fun y p => Mark V Q R p (V.ordered x y)) from ⟨t.1,exp⟩)
  · intro y hy
    obtain ⟨r,k,_,z⟩ := u _ _ hx hy n
    have sub : V.sub (V.succ V.empty) a := fun _ i => ((V.mem_succ _ _).mp i).elim
      (fun t => (V.laws.empty_spec _ t).elim) (fun d => d.symm ▸ h)
    exact ⟨r,cut_inside s.right l sub _ k,z⟩
  exact fun _ _ _ _ _ _ _ _ _ l₀ l₁ u₀ i j =>
    no_coincidence s m l₀ l₁ ((l _).mp u₀).1 i j

end IU13B1.Sparse
