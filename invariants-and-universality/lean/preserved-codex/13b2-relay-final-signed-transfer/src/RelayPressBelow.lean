import RelayInternalWorld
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

open IU13B1.Reflection

theorem cof_from_above (e : Inclusion V E) (h : V.mem a V.omegaTwo)
    (w : e.j V.omegaOne = E.omegaOne) (k : E.Cofinality E.omegaOne (e.j a)) :
    V.Cofinality V.omegaOne a := by
  have y := (k.2.1.choose_spec.1.2 _ E.laws.omegaOne_spec.2.1).1
  obtain ⟨x,i,_⟩ := (e.members _ _).mp y
  obtain ⟨g,m,t⟩ := onto_of_small (ordinal_small h) ⟨x,i⟩
  refine ⟨V.laws.omegaOne_spec.1,⟨g,m,?_⟩,?_⟩
  · intro z l
    obtain ⟨n,v,rfl⟩ := t _ l
    exact ⟨_,v,.inl rfl⟩
  intro z l b
  exact k.2.2 _ (w ▸ (e.mem _ _).mpr l) (iso_image e (A := z) (k := a) b)

theorem club_fiber (b : Bank13B2.Club V B) :
    ∃ S, Stationary V S ∧ ∀ a, V.mem a S → V.mem a B ∧ V.Cofinality V.omegaOne a := by
  obtain ⟨_,d⟩ := V.relate V.omegaTwo V.omegaTwo (V.env B)
    (fun s => V.mem (s 1) (s 2) ∧ V.mem (s 0) (s 1)) (by int16410)
  obtain ⟨f,m,o⟩ := select d (by
    intro a i
    obtain ⟨z,l,k⟩ := b.unb _ i
    exact ⟨z,b.sub _ l,l,k⟩)
  obtain ⟨S,u,l⟩ := IU13B1.Reflection.cuts m
  refine ⟨_,u,?_⟩
  intro a i
  obtain ⟨v,c,h⟩ := (l _).mp i
  refine ⟨b.closed _ v ⟨⟨_,(h.2.1.choose_spec.1.2 _ V.laws.omegaOne_spec.2.1).1⟩,?_⟩,h⟩
  intro x t
  have y := V.laws.omegaTwo_spec.1.1.1 _ v _ t
  exact ⟨_,(o _ y).1,c _ _ t (m.2 _ y).2,(o _ y).2⟩

end IU13B2.Dyadic.InternalTree.Loom
