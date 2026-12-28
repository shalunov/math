import WeftColumnCode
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
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

theorem dSectionImage (V : ZFCModel.{0}) (o h p a b c A x z : Nat) :
    V.D (fun s => sectionImage V (s o) (s h) (s p) (s a) (s b) (s c) (s A) (s x) (s z)) := by
  unfold sectionImage savedGraph deck ZFCModel.Rel pairRow Bit Address Lit Settled Downward Dark
  sets16410

def sectionList (V : ZFCModel.{0}) (π A f : V.obj) :=
  V.Map f (C V) (C V) ∧ ∀ x, V.mem x (C V) →
    sectionImage V V.omega (C V) π V.empty V.one V.two A x (V.app f x)

theorem section_list (d : Grid V π) (w : vertical V A) : ∃ f, sectionList V π A f := by
  obtain ⟨_,r⟩ := V.relate (C V) (C V)
    (push V.omega (push (C V) (push π (push V.empty (push V.one (push V.two (V.env A)))))))
    (fun s => sectionImage V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (dSectionImage V 5 6 7 8 9 10 11 0 1)
  change V.Rel (C V) (C V) _ (sectionImage V V.omega (C V) π V.empty V.one V.two A) at r
  apply select r
  intro x m
  obtain ⟨B,t,h⟩ := w _ m
  obtain ⟨z,_,_,_,a,b,c⟩ := code_borel d t
  exact ⟨z,a,_,_,_,b,fun _ l => (h _ l).symm.trans (c _ l)⟩

theorem list_vertical (l : sectionList V π A f) : vertical V A := by
  intro x m
  obtain ⟨_,K,_,w,h⟩ := l.2 _ m
  obtain ⟨d,_,_,c⟩ := saved_iff.mp w
  obtain ⟨B,b,t⟩ := borel_circuit c K d.2.2.1
  exact ⟨B,b,fun y j => (t y j).trans (h y j).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
