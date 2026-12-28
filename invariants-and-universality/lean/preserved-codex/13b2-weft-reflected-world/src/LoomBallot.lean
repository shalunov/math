import LoomSingle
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

/-- T compares an ordinary ground object to a name over the restricted
assignment order P. The third coordinate is the name. -/
def Vote (V : ZFCModel.{0}) (P T p x y : V.obj) :=
  ∃ b t, Below V P p t ∧ V.atPair y b t ∧ BinaryNames.Row V T p x b

def Seats (V : ZFCModel.{0}) (T p x y : V.obj) :=
  ∃ a, V.mem a x ∧ BinaryNames.Row V T p a y

def Ahead (V : ZFCModel.{0}) (P T p x y : V.obj) :=
  ∀ q a, Below V P q p → V.mem a x → ∃ r, Below V P r q ∧ Vote V P T r a y

def Behind (V : ZFCModel.{0}) (P T p x y : V.obj) :=
  ∀ q b t, Below V P q p → Below V P q t → V.atPair y b t →
    ∃ r, Below V P r q ∧ Seats V T r x b

def Paired (V : ZFCModel.{0}) (P T : V.obj) :=
  ∀ p x y, V.mem p P → BinaryNames.Row V T p x y →
    Ahead V P T p x y ∧ Behind V P T p x y

def LocalRows (V : ZFCModel.{0}) (U P D T : V.obj) :=
  ∀ w, V.mem w T ↔ V.mem w D ∧
    ∃ Z, V.mem Z U ∧ V.sub Z D ∧ Paired V P Z ∧ V.mem w Z

macro "loomFO" : tactic => `(tactic|
  repeat first | apply BinaryNames.dRow | apply BinaryNames.dBelow | apply ZFCModel.D.atPair |
    apply ZFCModel.D.sub | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.both |
    apply ZFCModel.D.either | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.iff |
    apply ZFCModel.D.some | apply ZFCModel.D.every)

theorem paired_def (V : ZFCModel.{0}) (P T : Nat) :
    V.D (fun s => Paired V (s P) (s T)) := by
  unfold Paired Ahead Behind Vote Seats
  loomFO

def SeparatesRows (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ P D, V.mem P U → V.mem D U → ∃ T, V.mem T U ∧ LocalRows V U P D T

theorem separates_rows (h : Universe V k d H) : SeparatesRows V H := by
  intro P D _ i
  obtain ⟨T,t⟩ := V.cut D (push H (push D (V.env P)))
    (fun s => ∃ Z, V.mem Z (s 1) ∧ V.sub Z (s 2) ∧ Paired V (s 3) Z ∧ V.mem (s 0) Z)
    (by repeat first | apply paired_def | apply ZFCModel.D.sub | apply ZFCModel.D.atom | apply ZFCModel.D.both | apply ZFCModel.D.some)
  exact ⟨_,h.subset i (fun _ j => ((t _).mp j).1),t⟩

theorem paired_mono (u : V.sub S T)
    (h : Ahead V P S p x y ∧ Behind V P S p x y) :
    Ahead V P T p x y ∧ Behind V P T p x y := by
  constructor
  · intro q a l w
    obtain ⟨_,k,b,t,e,d,r⟩ := h.1 _ _ l w
    exact ⟨_,k,b,t,e,d,u _ r⟩
  intro q b t l e d
  obtain ⟨_,k,a,w,r⟩ := h.2 _ _ _ l e d
  exact ⟨_,k,a,w,u _ r⟩

theorem LocalRows.paired (m : LocalRows V U P D T) : Paired V P T := by
  intro p x y i r
  obtain ⟨_,Z,z,l,a,v⟩ := (m _).mp r
  exact paired_mono (S := Z) (fun _ w => (m _).mpr ⟨l _ w,Z,z,l,a,w⟩) (a _ _ _ i v)

theorem LocalRows.insert (m : LocalRows V U P D T) (o : Basis V U)
    (i : V.mem D U) (j : V.mem T U) (l : BinaryNames.Row V D p x y)
    (b : Ahead V P T p x y ∧ Behind V P T p x y) : BinaryNames.Row V T p x y := by
  let a := V.ordered p (V.ordered x y)
  have g : V.sub T (V.adjoin T a) := fun _ v => (V.adjoin_iff _ _ _).mpr (.inl v)
  apply (m _).mpr
  refine ⟨l,_,o.adjoin j (o.transitive _ i a l),?_,?_,(V.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  · intro z t
    rcases (V.adjoin_iff _ _ _).mp t with t|rfl
    · exact ((m _).mp t).1
    exact l
  intro q u v w r
  rcases (V.adjoin_iff _ _ _).mp r with k|k
  · exact paired_mono g (m.paired _ _ _ w k)
  obtain ⟨rfl,k₀⟩ := ordered_inj (M := V) k
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k₀
  exact paired_mono g b

end IU13B2.Dyadic.InternalTree.Loom
