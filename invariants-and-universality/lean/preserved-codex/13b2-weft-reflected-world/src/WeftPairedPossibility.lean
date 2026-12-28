import WeftJointTest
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

def pairedPositive (M : Presentation O) (g : Generic O G) (a : GraphReader V)
    (A L K π i x y : V.obj) (β : Prop) :=
  let e := checkInclusion M g
  ∃ H b v t, runs a e H b v ∧ inputTape M g a t ∧
    pairedPoint (extension M g) (e.j A) (e.j L) (e.j K) (e.j π) (e.j i)
      H b v (e.j a.tags) (e.j x) (e.j y) β t

def jointPossible (M : Presentation O) (a : GraphReader V) (A L K π i x y : V.obj) (β : Prop) :=
  ∃ q, O.valid q ∧ ∀ {G : Set V.obj}, ∀ g : Generic O G,
    q ∈ G → pairedPositive M g a A L K π i x y β

theorem paired_positive (a : Circuit V A L R f) (m : V.mem i A) (d : Grid V π)
    (s : atSection V A L K π i x u) (M : Presentation O) (g : Generic O G)
    (r : GraphReader V) (y : V.obj) (β : Prop) :
    positiveTest M g r x y u β ↔ pairedPositive M g r A L K π i x y β := by
  obtain ⟨l,k,w,rfl⟩ := s
  refine exists_congr fun H => exists_congr fun b => exists_congr fun v => exists_congr fun t =>
    and_congr_right fun h => and_congr_right fun c => ?_
  have l₀ := (h.1.2.1.1.2 _ c.1).1
  unfold pointTest pairedPoint
  rw [section_test (checkInclusion M g) d w a m l₀]

theorem paired_possible (a : Circuit V A L R f) (m : V.mem i A) (d : Grid V π)
    (s : atSection V A L K π i x u) (M : Presentation O)
    (r : GraphReader V) (y : V.obj) (β : Prop) :
    possible M r x y u β ↔ jointPossible M r A L K π i x y β := by
  refine exists_congr fun q => and_congr_right fun _ => ?_
  exact ⟨fun h {_} g b => (paired_positive a m d s M g r y β).mp (h g b),
    fun h {_} g b => (paired_positive a m d s M g r y β).mpr (h g b)⟩

end IU13B2.Dyadic.InternalTree.Loom
