import LoomBallot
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

open BinaryNames (Below dBelow)
open Fragment

def Excludes (V : ZFCModel.{0}) (P T p x y : V.obj) :=
  (∃ a, V.mem a x ∧ ¬ ∃ r, Below V P r p ∧ Vote V P T r a y) ∨
  (∃ b t, Below V P p t ∧ V.atPair y b t ∧ ¬ ∃ r, Below V P r p ∧ Seats V T r x b)

def Ticket (V : ZFCModel.{0}) (P T p x y : V.obj) :=
  BinaryNames.Row V T p x y ∨ Excludes V P T p x y

def Poss (V : ZFCModel.{0}) (P T p x y : V.obj) :=
  Vote V P T p x y ∨ ¬∃ r, Below V P r p ∧ Vote V P T r x y

def Inv (V : ZFCModel.{0}) (P T p x y : V.obj) :=
  Seats V T p x y ∨ ¬∃ r, Below V P r p ∧ Seats V T r x y

def Questions (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ P T x y, V.mem P U → V.mem T U → V.mem x U → V.mem y U →
    (∃ B, V.mem B U ∧ ∀ p, V.mem p B ↔ V.mem p P ∧ Ticket V P T p x y) ∧
    (∃ B, V.mem B U ∧ ∀ p, V.mem p B ↔ V.mem p P ∧ Poss V P T p x y) ∧
    (∃ B, V.mem B U ∧ ∀ p, V.mem p B ↔ V.mem p P ∧ Inv V P T p x y)

theorem questions (h : Universe V k d H) : Questions V H := by
  intro P T x y i _ _ _
  let a := push P (push T (push x (V.env y)))
  obtain ⟨_,w⟩ := V.cut P a (fun s => Ticket V (s 1) (s 2) (s 0) (s 3) (s 4))
    (by unfold Ticket Excludes Vote Seats; loomFO)
  obtain ⟨_,b⟩ := V.cut P a (fun s => Poss V (s 1) (s 2) (s 0) (s 3) (s 4))
    (by unfold Poss Vote; loomFO)
  obtain ⟨_,e⟩ := V.cut P a (fun s => Inv V (s 1) (s 2) (s 0) (s 3) (s 4))
    (by unfold Inv Seats; loomFO)
  exact ⟨⟨_,h.subset i (fun _ j => ((w _).mp j).1),w⟩,
    ⟨_,h.subset i (fun _ j => ((b _).mp j).1),b⟩,_,h.subset i (fun _ j => ((e _).mp j).1),e⟩

def RoomFor (V : ZFCModel.{0}) (P D R : V.obj) :=
  ∀ p a b, BinaryNames.Row V R p a b ↔ V.mem p P ∧ V.mem a D ∧ V.mem b D

def cutAbove (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ x y, V.mem x U → V.mem y U → ∃ D, V.mem D U ∧ V.isTrans D ∧ V.mem x D ∧ V.mem y D

theorem cut_above (h : Universe V k d H) : cutAbove V H := by
  intro x y a b
  obtain ⟨T,t,m,c⟩ := (h.member _).mp (h.pair a b)
  exact ⟨T,h.subset_member t c (refl _),t,
    t _ m _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    t _ m _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem room_for (o : Operations V U) (a : V.mem P U) (b : V.mem D U) :
    ∃ R, V.mem R U ∧ RoomFor V P D R := by
  obtain ⟨_,t,l⟩ := o.product b b
  obtain ⟨_,i,h⟩ := o.product a t
  exact ⟨_,i,fun _ _ _ => (product_entry h _ _).trans (and_congr Iff.rfl (product_entry l _ _))⟩

theorem finer (u : Below V P a b) (v : Below V P b c) : Below V P a c :=
  ⟨u.1,v.2.1,down v.2.2 u.2.2⟩

theorem ticket (b : Basis V U) (r : RoomFor V P D R) (l : LocalRows V U P R T)
    (h : V.mem R U) (i : V.mem T U) (e : V.mem x D) (d : V.mem y D)
    (m : V.mem p P) : ∃ q, Below V P q p ∧ Ticket V P T q x y := by
  by_cases a : ∃ q, Below V P q p ∧ Excludes V P T q x y
  · obtain ⟨_,l,g⟩ := a
    exact ⟨_,l,.inr g⟩
  refine ⟨p,⟨m,m,refl _⟩,.inl (l.insert b h i ((r _ _ _).mpr ⟨m,e,d⟩) ⟨?_,?_⟩)⟩
  · exact fun _ _ z u => Classical.byContradiction fun w => a ⟨_,z,.inl ⟨_,u,w⟩⟩
  exact fun _ _ _ z u v => Classical.byContradiction fun w => a ⟨_,z,.inr ⟨_,_,u,v,w⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
