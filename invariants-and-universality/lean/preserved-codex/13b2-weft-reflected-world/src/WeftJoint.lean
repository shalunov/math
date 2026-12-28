import WeftSectionMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}

theorem compile_joint (a : Circuit V A L R f) (m : V.mem i A) (K π : V.obj) :
    ∃ D g, constraints V D ∧ V.Map g (C V) D ∧ compiled V A L K π i g := by
  obtain ⟨B,g,t,u⟩ := section_map V A L K π i
  obtain ⟨D,v⟩ := V.cut B (push (C V) (V.env g))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  refine ⟨D,g,?_,⟨t.1,fun x w =>
    ⟨(v _).mpr ⟨(t.2 x w).1,_,w,(t.2 x w).2⟩,(t.2 x w).2⟩⟩,u⟩
  intro y b
  obtain ⟨_,x,w,l⟩ := (v _).mp b
  obtain ⟨L',K',h,e⟩ := u x w
  obtain ⟨R',f',c⟩ := section_rank a h
  exact ⟨_,_,K',i,_,_,(map_at t l).symm.trans e,(V.mem_succ _ _).mpr (.inl m),c⟩

def jointPoint (V : ZFCModel.{0}) (B A L K π i : V.obj) (e : Inclusion V E) (v t : E.obj) :=
  E.mem t (C E) ∧ ∀ x, V.mem x (C V) →
    (E.atPair (e.j B) (e.j x) (E.app v (e.j x)) ↔
      pairedTest E (e.j A) (e.j L) (e.j K) (e.j π) (e.j i) (e.j x) t)

theorem joint_iff (a : Circuit V A L R f) (m : V.mem i A) (d : Grid V π)
    (c : compiled V A L K π i g) (e : Inclusion V E) (B : V.obj) (v t : E.obj) :
    jointPoint V B A L K π i e v t ↔ graphPoint V B g e v t := by
  refine and_congr_right fun r => forall_congr' fun x => forall_congr' fun h => ?_
  obtain ⟨_,_,w,q⟩ := c x h
  rw [q,section_test e d w a m r]

end IU13B2.Dyadic.InternalTree.Loom
