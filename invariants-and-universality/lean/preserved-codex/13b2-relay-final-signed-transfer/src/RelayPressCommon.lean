import RelayPressContinuity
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

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.freeze_relation (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    (c : Bank13B2.Club V B) {Z : (extension M₁ g₁).obj}
    {W : (extension M₁ g₁).obj → (extension M₁ g₁).obj → Prop}
    (test : (extension M₁ g₁).Rel (extension M₁ g₁).omegaTwo (C (extension M₁ g₁)) Z W)
    (cover : ∀ b, V.mem b B → V.Cofinality V.omegaOne b →
      ∃ x, (extension M₁ g₁).mem x ((extension M₁ g₁).app D₁ ((checkInclusion M₁ g₁).j b)) ∧
        W ((checkInclusion M₁ g₁).j b) x) :
    let E := extension M₁ g₁
    let v := checkInclusion M₁ g₁
    ∃ i S x X, E.mem i E.omegaTwo ∧ Stationary E S ∧ E.mem x (E.app D₁ i) ∧
      E.sub X S ∧ Bank13B2.unbounded E X ∧
      (∀ a, E.mem a S → E.mem i a) ∧
      ∀ a, E.mem a X → (∃ b, V.mem b B ∧ V.Cofinality V.omegaOne b ∧ v.j b = a) ∧
        E.mem x (E.app D₁ a) ∧ W a x := by
  intro E v
  obtain ⟨U,u,m⟩ := t.stationary hc c
  obtain ⟨_,z⟩ := E.relate U (C E) (push D₁ (E.env Z))
    (fun s => rowOf E (s 2) (s 0) (s 1) ∧ E.atPair (s 3) (s 0) (s 1))
    (by unfold rowOf; int16410)
  obtain ⟨f,w,l⟩ := select z (by
    intro a h
    obtain ⟨b,k,p,rfl⟩ := (m _ h).1
    obtain ⟨x,j,d⟩ := cover _ k p
    have n := t.rows.contains (u.1 _ h) j
    exact ⟨x,n,(t.rows.row (u.1 _ h)).mpr j,(test.2 _ _ (u.1 _ h) n).mpr d⟩)
  have row (a) (h : E.mem a U) : E.mem (E.app f a) (E.app D₁ a) :=
    (t.rows.row (u.1 _ h)).mp (l a h).1
  obtain ⟨i,S,x,X,b,o,n,d,k,p,j,y⟩ := freeze u w t.rows.graph (t.small hc)
    (fun _ h => (m _ h).2 _ (row _ h))
  refine ⟨i,S,x,X,b,o,k,p,j,fun _ h => (d _ h).1,?_⟩
  intro a h
  have h₀ := n _ (p _ h)
  rw [← y _ h]
  exact ⟨(m _ h₀).1,row _ h₀,(test.2 _ _ (u.1 _ h₀) (w.2 _ h₀).1).mp (l _ h₀).2⟩

end IU13B2.Dyadic.InternalTree.Loom
