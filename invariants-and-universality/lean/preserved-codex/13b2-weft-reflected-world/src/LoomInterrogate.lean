import LoomQuestions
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

open BinaryNames (Below)
open Fragment

def Mark (V : ZFCModel.{0}) (F T x y : V.obj) :=
  ∃ p, V.mem p F ∧ BinaryNames.Row V T p x y

def Selected (V : ZFCModel.{0}) (P F T x y : V.obj) :=
  ∃ p, V.mem p F ∧ Vote V P T p x y

theorem meet_question {φ : V.obj → Prop} (g : FilterOver V U P F)
    (c : ∃ B, V.mem B U ∧ ∀ p, V.mem p B ↔ V.mem p P ∧ φ p)
    (s : ∀ p, V.mem p P → ∃ q, Below V P q p ∧ φ q) :
    ∃ p, V.mem p F ∧ φ p := by
  obtain ⟨_,j,b⟩ := c
  obtain ⟨p,a,w⟩ := g.meets _ j ⟨fun _ i => ((b _).mp i).1,fun p i => by
    obtain ⟨_,l,t⟩ := s p i
    exact ⟨_,(b _).mpr ⟨l.1,t⟩,l.2.2⟩⟩
  exact ⟨_,a,((b _).mp w).2⟩

theorem lower_pair (g : FilterOver V U P F) (a : V.mem p F) (b : V.mem q F) :
    ∃ t, V.mem t F ∧ Below V P t p ∧ Below V P t q := by
  obtain ⟨_,m,i,j⟩ := g.directed _ _ a b
  exact ⟨_,m,⟨g.sub _ m,g.sub _ a,i⟩,g.sub _ m,g.sub _ b,j⟩

theorem LocalRows.below (b : Basis V U) (l : LocalRows V U P R T)
    (h : V.mem R U) (i : V.mem T U) (r : RoomFor V P D R)
    (k : Below V P p q) (m : BinaryNames.Row V T q x y) : BinaryNames.Row V T p x y := by
  have z := ((r _ _ _).mp ((l _).mp m).1).2
  have v := l.paired _ _ _ k.2.1 m
  exact l.insert b h i ((r _ _ _).mpr ⟨k.1,z⟩)
    ⟨fun _ _ w => v.1 _ _ (finer w k),fun _ _ _ w => v.2 _ _ _ (finer w k)⟩

theorem decision {φ : V.obj → Prop} (g : FilterOver V U P F)
    (c : ∃ B, V.mem B U ∧ ∀ p, V.mem p B ↔ V.mem p P ∧
      (φ p ∨ ¬∃ r, Below V P r p ∧ φ r))
    (s : ∃ p, V.mem p F ∧ ∀ q, Below V P q p → ∃ r, Below V P r q ∧ φ r) :
    ∃ p, V.mem p F ∧ φ p := by
  obtain ⟨p,k,z⟩ := s
  obtain ⟨q,d,v|v⟩ := meet_question g c (fun a i => by
    by_cases l : ∃ r, Below V P r a ∧ φ r
    · obtain ⟨_,t,w⟩ := l
      exact ⟨_,t,.inl w⟩
    exact ⟨_,⟨i,i,refl _⟩,.inr l⟩)
  · exact ⟨_,d,v⟩
  obtain ⟨_,_,j,b⟩ := lower_pair g k d
  obtain ⟨_,a,e⟩ := z _ j
  exact (v ⟨_,finer a b,e⟩).elim

theorem selected_iff (b : Basis V U) (l : LocalRows V U P R T)
    (h : V.mem R U) (i : V.mem T U) (r : RoomFor V P D R)
    (g : FilterOver V U P F) :
    Selected V P F T x y ↔ ∃ u, Read.Live V F y u ∧ Mark V F T x u := by
  constructor
  · rintro ⟨p,j,a,t,k,c,m⟩
    exact ⟨_,⟨_,g.weaker _ _ j k.2.1 k.2.2,c⟩,_,j,m⟩
  rintro ⟨_,⟨_,w,d⟩,_,z,m⟩
  obtain ⟨_,v,t,a⟩ := lower_pair g w z
  exact ⟨_,v,_,_,t,d,l.below b h i r a m⟩

end IU13B2.Dyadic.InternalTree.Loom
