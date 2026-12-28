import RelayIndexExact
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def pointsTo (V : ZFCModel.{0}) (π S J : V.obj) (a : Plate V) (n : V.obj) :=
  V.mem n a.D ∧ ∃ X g, Diagram V π X g a.r ∧ inColumn V g X S a.D ∧ V.app g n = J

def linkedLength (V : ZFCModel.{0}) (π : V.obj) (a : Plate V) (n r D j : V.obj) :=
  ∃ T f, downwardClosed V π r T ∧ V.sub T D ∧ columnLink V π a.r a.D r T f ∧
    linkedIndices V π a.D T f n j

theorem signedPanel.point {a : Plate V} (c : signedPanel V l π S P L r₀ a)
    (m : V.mem J S) : ∃ n, pointsTo V π S J a n := by
  obtain ⟨_,_,_,_,_,X,g,e,k,_⟩ := c
  obtain ⟨n,i,j⟩ := e.locate k m
  exact ⟨n,i,X,g,e,k,j⟩

theorem pointsTo.write {a : Plate V} (p : pointsTo V π S J a n)
    (g : Grid V π) (t : V.isTrans S) (b : Diagram V π Y d r) (k : inColumn V d Y U D)
    (w : V.sub S U) : ∃ j, linkedLength V π a n r D j ∧ V.mem j D ∧ V.app d j = J := by
  obtain ⟨m,X,y,e,u,rfl⟩ := p
  obtain ⟨T,_,h⟩ := b.column (fun _ x => k.1 _ (w _ x))
  obtain ⟨f,h₀,l₀⟩ := e.link b g u h
  have sub : V.sub T D := by
    intro x v
    obtain ⟨a',u'⟩ := (h.2 _).mp v
    exact (k.2 _).mpr ⟨a',w _ u'⟩
  obtain ⟨j,s,o⟩ := h₀.forward _ m
  exact ⟨j,⟨T,f,b.down t h,sub,h₀,m,s,o⟩,sub _ s, ((l₀ _ _ m s).mp o).symm⟩

theorem pointsTo.read {a : Plate V} (p : pointsTo V π S J a n)
    (t : V.isTrans S) (b : Diagram V π Y d r) (v : linkedLength V π a n r D j) :
    V.mem j D ∧ V.app d j = J := by
  obtain ⟨m,X,y,e,u,rfl⟩ := p
  obtain ⟨T,f,g,sub,h,_,s,o⟩ := v
  exact ⟨sub _ s,(h.agree e b (e.down t u) g m s o).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
