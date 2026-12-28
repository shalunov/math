import WeftGraphTests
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

/-- Pack the fixed input on row zero and the variable on row one. -/
def JoinBits (V : ZFCModel.{0}) (π x y t : V.obj) :=
  ∀ n, V.mem n t ↔ (∃ i, V.mem i x ∧ Address V π V.empty i n) ∨ ∃ i, V.mem i y ∧ Address V π V.one i n

def rowLink (V : ZFCModel.{0}) (π K z i j : V.obj) :=
  ∃ n, V.atPair K i n ∧ Address V π z j n

def pinned (V : ZFCModel.{0}) (π K z x i : V.obj) :=
  ∃ j, V.mem j x ∧ rowLink V π K z i j

theorem join_bits (d : Grid V π) (x y : V.obj) :
    ∃ t, V.mem t (C V) ∧ JoinBits V π x y t := by
  obtain ⟨T,_,m,_⟩ := d
  have bound {q i n} (v : Address V π q i n) : V.mem n V.omega :=
    (pair_domain m (address_iff.mp v)).2
  obtain ⟨t,h⟩ := V.cut V.omega (push x (push y (push π (push V.empty (V.env V.one)))))
    (fun s => (∃ i, V.mem i (s 1) ∧ Address V (s 3) (s 4) i (s 0)) ∨
      ∃ i, V.mem i (s 2) ∧ Address V (s 3) (s 5) i (s 0)) (by unfold Address; int16410)
  refine ⟨t,(V.laws.power_spec _ _).mpr (fun _ u => ((h _).mp u).1),?_⟩
  intro n
  refine (h _).trans ⟨And.right,?_⟩
  rintro w
  exact ⟨w.elim (fun ⟨_,_,v⟩ => bound v) (fun ⟨_,_,v⟩ => bound v),w⟩

theorem join_hits (h : JoinBits V π x y t) (i K : V.obj) :
    (∃ n, V.mem n t ∧ V.atPair K i n) ↔
      pinned V π K V.empty x i ∨ pinned V π K V.one y i := by
  constructor
  · rintro ⟨n,a,b⟩
    rcases (h n).mp a with ⟨j,m,z⟩|⟨j,m,z⟩
    · exact .inl ⟨j,m,n,b,z⟩
    exact .inr ⟨j,m,n,b,z⟩
  rintro (⟨j,m,n,b,z⟩|⟨j,m,n,b,z⟩)
  · exact ⟨n,(h _).mpr (.inl ⟨_,m,z⟩),b⟩
  exact ⟨n,(h _).mpr (.inr ⟨_,m,z⟩),b⟩

end IU13B2.Dyadic.InternalTree.Loom
