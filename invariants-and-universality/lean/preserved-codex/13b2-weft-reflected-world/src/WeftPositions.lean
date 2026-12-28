import WeftInstalled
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

theorem take_positions (h : V.Product δ V.omega X) (w : Circuit V A₁ L₁ δ g₀) :
    ∃ g, Positions V A₁ L₁ δ X g := by
  obtain ⟨b,m,n⟩ := w.1
  obtain ⟨_,q⟩ := V.relate A₁ X (push g₀ (V.env b))
    (fun s => ∃ α i, V.atPair (s 2) (s 0) α ∧ V.atPair (s 3) (s 0) i ∧
      s 1 = V.ordered α i) (by int16410)
  change V.Rel A₁ X _ (fun i y => ∃ α j, V.atPair g₀ i α ∧ V.atPair b i j ∧ y = V.ordered α j) at q
  obtain ⟨g,u,p⟩ := select q fun i k =>
    ⟨_,(h _).mpr ⟨_,_,(w.2.1.2 _ k).1,(m.2 _ k).1,rfl⟩,_,_,
      (w.2.1.2 _ k).2,(m.2 _ k).2,rfl⟩
  have a (i) (k : V.mem i A₁) : V.app g i = V.ordered (V.app g₀ i) (V.app b i) := by
    obtain ⟨_,_,t,l,e⟩ := p i k
    rw [map_at w.2.1 t,map_at m l,e]
  refine ⟨g,u,?_,?_⟩
  · intro i j k l e
    rw [a i k,a j l] at e
    exact n _ _ k l (ordered_inj (M := V) e).2
  intro i j k l t
  rw [a i k,a j l,down_pairs]
  exact .inr (w.2.2 _ _ k l t)

def couple (V : ZFCModel.{0}) (A₁ L₁ K₁ δ Ω g p d : V.obj) :=
  ∃ i, V.mem i A₁ ∧ V.atPair g i p ∧
    ((∃ j, V.mem j A₁ ∧ V.atPair g j d ∧ V.atPair L₁ i j) ∨
      ∃ n, V.mem n Ω ∧ d = V.ordered δ n ∧ V.atPair K₁ i n)

def selected (V : ZFCModel.{0}) (A₁ L₁ K₁ δ X Y g D : V.obj) :=
  V.Rel X Y D (couple V A₁ L₁ K₁ δ V.omega g)

end IU13B2.Dyadic.InternalTree.Loom
