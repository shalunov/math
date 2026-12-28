import WeftJoint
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

def pairedPoint (V : ZFCModel.{0}) (A L K π i H f v k x y : V.obj) (β : Prop) (t : V.obj) :=
  V.mem t H ∧ Pass V V.omega (C V) k V.empty V.empty x y (V.app v t) ∧
    (pairedTest V A L K π i x (V.app f t) ↔ β)

theorem paired_event (a : Circuit V A L R f) (m : V.mem i A)
    (b : BorelC V H) (c : BorelMap V g) (j : BorelMap V v) (d₀ : Grid V π) (K k x y : V.obj) (β : Prop) :
    Event V (pairedPoint V A L K π i H g v k x y β) := by
  obtain ⟨l,u,w⟩ := fixed_data V A L K π x
  obtain ⟨_,_,d⟩ := section_rank a w
  obtain ⟨B,q,s⟩ := borel_circuit d u ((V.mem_succ _ _).mpr (.inl m))
  have h : Event V (pairedTest V A L K π i x) := by
    refine ⟨B,q,?_⟩
    intro y r
    apply (s y r).trans
    constructor
    · intro t
      obtain ⟨z,n,p⟩ := join_bits d₀ x y
      exact ⟨_,n,p,(section_value a w r m p).mp t⟩
    rintro ⟨_,_,p,t⟩
    exact (section_value a w r m p).mpr t
  have e : Event V (fun t => V.mem t H) := ⟨H,b,fun _ _ => Iff.rfl⟩
  apply e.both
  apply (pull_event j (pass_event V k V.empty V.empty x y)).both
  have r := pull_event c h
  by_cases p : β
  · exact r.agree fun _ _ => (iff_of_eq (iff_true _)).symm.trans (iff_congr Iff.rfl (iff_true_intro p).symm)
  exact r.neg.agree fun _ _ => (iff_of_eq (iff_false _)).symm.trans (iff_congr Iff.rfl (iff_false_intro p).symm)

end IU13B2.Dyadic.InternalTree.Loom
