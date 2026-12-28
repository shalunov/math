import RelayBindGap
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


theorem trivial_collapse (h : FirstTrace.Fragment V U) (n : Count V U) :
    ∃ f, Collapse V U U U f [] ∧ ∀ x, V.mem x U → V.app f x = x := by
  have a : Fragment.Hull V U U [] := by
    refine ⟨refl _,n,h.omega,fun _ _ i j => h.ordered i j,fun _ i _ => h.transitive _ i,?_,
      by intro _ i; cases i⟩
    intro x y i j u
    exact V.laws.ext x y (fun z =>
      ⟨fun m => (u z (h.transitive _ i _ m)).mp m,
        fun m => (u z (h.transitive _ j _ m)).mpr m⟩)
  obtain ⟨A,B,f,k⟩ := Fragment.graph V U
  have e := k.total
  subst A
  have c : Collapse V U U B f [] := ⟨a,k⟩
  have id₀ : ∀ x, V.mem x U → V.app f x = x :=
    fun x m => Collapse.identity_below c h.transitive (refl _) m (h.transitive _ m)
  have d : B = U := by
    apply V.laws.ext
    intro x
    constructor
    · intro m
      obtain ⟨y,t,rfl⟩ := c.maps.2 _ m
      rwa [id₀ _ t]
    intro t
    have p := (c.maps.1.2 _ t).1
    rwa [id₀ _ t] at p
  subst B
  exact ⟨f,c,id₀⟩

theorem literal_filter (id₀ : ∀ x, V.mem x U → V.app f x = x)
    (g : LocalFilter V B R U G) : ownFilter V U f G = G := by
  ext p
  constructor
  · rintro ⟨x,k,v,rfl⟩
    rwa [id₀ _ k]
  intro m
  have k := (g.inside _ m).1
  exact ⟨p,k,m,id₀ _ k⟩

end IU13B2.Dyadic.InternalTree.Loom
