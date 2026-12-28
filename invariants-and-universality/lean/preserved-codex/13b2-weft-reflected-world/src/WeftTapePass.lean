import WeftRootPass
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

theorem tape_pass (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (i : V.mem J V.omegaOne) (j : V.mem V.empty J)
    (s : Cross.Stage V Q L U D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (l : Cut V P V.empty Q₀) (r : Cut V P (V.succ V.empty) R₀)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G)
    (a : Numbering V B k) (zero : V.atPair b n V.empty)
    (hx : V.mem x (C V)) (hy : V.mem y (C V)) :
    let E := extension M g
    let e := checkInclusion M g
    ∀ Z t v, E.Map Z (e.j V.omegaTwo) (C E) → E.mem t (C E) → TapeOf E (e.j π) (e.j b) Z t →
      Playback E (e.j π) (e.j n) v →
      (∃ I, ∃ h : Generic (internalOrder sys.iter.orderOn) I, segment V I Q = G ∧
        ∀ a, V.mem a J → LiteralAt sys h e k a (E.app Z (e.j a))) →
      (rootValue V Q₀ R₀ G x y ↔
        Pass E E.omega (C E) (e.j k) E.empty E.empty (e.j x) (e.j y) (E.app v t)) := by
  intro E e Z t v z t₀ t₁ v₀ u
  obtain ⟨I,h,p,q⟩ := u
  have b := (e.mem _ _).mpr s.here
  rw [playback_eq t₁ ((e.graph _ _ _).mpr zero) z b t₀ v₀]
  exact root_pass s m M g a hx hy (z.2 _ b).1
    (fun _ w => literal_zero sys h e (q _ j) l r c (ord_mem V.laws.omegaOne_spec.1.1 i) j p w)

def pointTest (V : ZFCModel.{0}) (K f v k x y u : V.obj) (β : Prop) (t : V.obj) :=
  V.mem t K ∧ Pass V V.omega (C V) k V.empty V.empty x y (V.app v t) ∧
    (testPoint V u (V.app f t) ↔ β)

theorem point_borel (m : BorelC V K) (h : BorelMap V f) (j : BorelMap V v)
    (w : constraints V D) (b : V.mem u D) (k x y : V.obj) (β : Prop) :
    Event V (pointTest V K f v k x y u β) := by
  have a : Event V (fun t => V.mem t K) := ⟨K,m,fun _ _ => Iff.rfl⟩
  have r := pull_event j (pass_event V k V.empty V.empty x y)
  have l := pull_event h (test_event w b)
  apply a.both
  apply r.both
  by_cases p : β
  · exact l.agree fun _ _ => (iff_of_eq (iff_true _)).symm.trans (iff_congr Iff.rfl (iff_true_intro p).symm)
  exact l.neg.agree fun _ _ => (iff_of_eq (iff_false _)).symm.trans (iff_congr Iff.rfl (iff_false_intro p).symm)

end IU13B2.Dyadic.InternalTree.Loom
