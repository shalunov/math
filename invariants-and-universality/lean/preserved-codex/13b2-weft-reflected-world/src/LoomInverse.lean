import WeftOne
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

def Pulls (V : ZFCModel.{0}) (X f A B : V.obj) :=
  ∀ x, V.mem x B ↔ V.mem x X ∧ ∃ y, V.atPair f x y ∧ V.mem y A

theorem pulls_def (V : ZFCModel.{0}) (X f A B : Nat) :
    V.D (fun s => Pulls V (s X) (s f) (s A) (s B)) := by
  unfold Pulls
  int16410

theorem pulls_iff (m : V.Map f X Y) :
    Pulls V X f A B ↔ ∀ x, V.mem x B ↔ V.mem x X ∧ V.mem (V.app f x) A := by
  unfold Pulls
  exact forall_congr' fun _ => iff_congr Iff.rfl (and_congr_right fun a =>
    ⟨fun ⟨_,v,w⟩ => (map_at m v).symm ▸ w,fun w => ⟨_,(m.2 _ a).2,w⟩⟩)

theorem inverse (V : ZFCModel.{0}) (X f A : V.obj) : ∃ B, Pulls V X f A B :=
  V.cut X (push f (V.env A)) (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2))
    (by int16410)

def Accepts (V : ZFCModel.{0}) (X f S A : V.obj) :=
  ∃ B, V.mem B S ∧ Pulls V X f A B

theorem inverse_union (m : V.Map f (C V) (C V)) (h : SigmaC V S)
    (w : V.Map F V.omega (V.power (C V)))
    (u : ∀ i, V.mem i V.omega → Accepts V (C V) f S (V.app F i))
    (l : UnionOf V F U) : Accepts V (C V) f S U := by
  obtain ⟨_,q⟩ := V.relate V.omega S (push F (push (C V) (V.env f)))
    (fun s => ∃ A, V.atPair (s 2) (s 0) A ∧ Pulls V (s 3) (s 4) A (s 1))
    (by unfold Pulls; int16410)
  change V.Rel V.omega S _ (fun i B => ∃ A, V.atPair F i A ∧ Pulls V (C V) f A B) at q
  obtain ⟨g,d,e⟩ := select q (fun i k => by
    obtain ⟨B,b,t⟩ := u _ k
    exact ⟨_,b,_,(w.2 _ k).2,t⟩)
  have g₀ : V.Map g V.omega (V.power (C V)) :=
    ⟨d.1,fun _ b => ⟨h.1 _ (d.2 _ b).1,(d.2 _ b).2⟩⟩
  obtain ⟨B,o⟩ := union_of g₀
  refine ⟨B,h.2.2.2.2 _ _ ⟨g₀,fun _ b => (d.2 _ b).1⟩ o,(pulls_iff m).mpr ?_⟩
  have a (i) (n : V.mem i V.omega) (x) :
      V.mem x (V.app g i) ↔ V.mem x (C V) ∧ V.mem (V.app f x) (V.app F i) := by
    obtain ⟨A,j,k⟩ := e _ n
    rw [map_at w j]
    exact (pulls_iff m).mp k x
  intro x
  rw [o,l]
  exact ⟨fun ⟨i,k,j⟩ => ⟨((a _ k _).mp j).1,i,k,((a _ k _).mp j).2⟩,
    fun ⟨t,i,k,j⟩ => ⟨_,k,(a _ k _).mpr ⟨t,j⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
