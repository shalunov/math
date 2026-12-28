import LoomBoundary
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

def Position (V : ZFCModel.{0}) (π z i j n m : V.obj) :=
  ∃ a b, Address V π z i a ∧ Address V π j n b ∧ Address V π a b m

theorem position_total (d : Grid V π) (u : V.mem z V.omega) (a : V.mem i V.omega)
    (b : V.mem j V.omega) (c : V.mem n V.omega) : ∃ m, V.mem m V.omega ∧ Position V π z i j n m := by
  obtain ⟨_,x,g⟩ := d.total u a
  obtain ⟨_,y,h⟩ := d.total b c
  obtain ⟨_,s,v⟩ := d.total x y
  exact ⟨_,s,_,_,g,h,v⟩

theorem position_unique (d : Grid V π) (x : Position V π z i j n m)
    (y : Position V π b c f g m) : z = b ∧ i = c ∧ j = f ∧ n = g := by
  obtain ⟨_,_,a,e,u⟩ := x
  obtain ⟨_,_,l,o,v⟩ := y
  obtain ⟨rfl,rfl⟩ := d.unique u v
  exact ⟨(d.unique a l).1,(d.unique a l).2,d.unique e o⟩

def Indices (V : ZFCModel.{0}) (o p l : V.obj) :=
  (∀ x y, V.atPair p x y → ∃ i, V.mem i o ∧ V.atPair l x i) ∧
    ∀ x y i b c, V.atPair p x y → V.atPair p b c → V.atPair l x i → V.atPair l b i →
      x = b ∧ y = c

theorem indices (h : Valid V p) : ∃ l, Indices V V.omega p l := by
  obtain ⟨_,⟨l,m,u⟩,_,k⟩ := asMap h
  refine ⟨l,fun _ _ a => ⟨_,m.2 _ (pair_domain k a).1⟩,?_⟩
  intro x y i b c a d e f
  obtain rfl := u _ _ (pair_domain k a).1 (pair_domain k d).1 ((map_at m e).trans (map_at m f).symm)
  exact ⟨rfl,(map_at k a).symm.trans (map_at k d)⟩

def Instruction (V : ZFCModel.{0}) (o c z u k p s H l d i j n : V.obj) :=
  (d = z ∧ ∃ v, V.mem v s ∧ V.atPair k v n) ∨
  (d = u ∧ ∃ x y, V.atPair p x y ∧ V.atPair l x i ∧ Fault V o c k s H x y j n)

def MarkedBit (V : ZFCModel.{0}) (π r d i j n : V.obj) :=
  ∃ m, V.mem m r ∧ Position V π d i j n m

def Commands (V : ZFCModel.{0}) (o c z u π k p s H r : V.obj) :=
  ∃ l, Indices V o p l ∧ ∀ d i j n, V.mem d o → V.mem i o → V.mem j o → V.mem n o →
    (MarkedBit V π r d i j n ↔ Instruction V o c z u k p s H l d i j n)

theorem instruction_def (V : ZFCModel.{0}) (o c z u k p s h l d i j n : Nat) :
    V.D (fun a => Instruction V (a o) (a c) (a z) (a u) (a k) (a p) (a s) (a h)
      (a l) (a d) (a i) (a j) (a n)) := by
  unfold Instruction
  repeat first | apply fault_def | apply D.atom | apply D.both | apply D.either | apply D.equal |
    apply D.atPair | apply D.some

end IU13B2.Dyadic.InternalTree.Loom
