import RelayInternalMaps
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

theorem shrink_product (c : Collapse V H A U f l) (a : V.mem X A)
    (b : V.mem Y A) (t : V.mem T A) (d : V.Product X Y T) :
    V.Product (V.app f X) (V.app f Y) (V.app f T) := by
  intro z
  constructor
  · intro m
    obtain ⟨_,i,j,rfl⟩ := (c.graph.image t).mp m
    obtain ⟨_,_,u,v,rfl⟩ := (d _).mp j
    obtain ⟨x,y⟩ := c.unpack i
    exact ⟨_,_,(c.reflects x a).mpr u,(c.reflects y b).mpr v,c.ordered i⟩
  rintro ⟨_,_,i,j,rfl⟩
  obtain ⟨x,m,u,rfl⟩ := (c.graph.image a).mp i
  obtain ⟨y,n,v,rfl⟩ := (c.graph.image b).mp j
  have e := c.hull.pairs _ _ m n
  rw [←c.ordered e,c.reflects e t]
  exact (d _).mpr ⟨_,_,u,v,rfl⟩

theorem shrink_square (c : Collapse V H A U f l) (a : V.mem α A)
    (b : V.mem X A) (r : V.mem R A) (d : ordinalSquare V α X R) :
    ordinalSquare V (V.app f α) (V.app f X) (V.app f R) := by
  refine ⟨shrink_ordinal c a d.1,shrink_product c a a b d.2.1,?_,?_⟩
  · intro z m
    obtain ⟨_,i,j,rfl⟩ := (c.graph.image r).mp m
    obtain ⟨_,_,u,v,rfl⟩ := d.2.2.1 _ j
    obtain ⟨x,y⟩ := c.unpack i
    exact ⟨_,_,(c.reflects x b).mpr u,(c.reflects y b).mpr v,c.ordered i⟩
  intro x y i j
  obtain ⟨_,u,v,rfl⟩ := (c.graph.image b).mp i
  obtain ⟨_,m,n,rfl⟩ := (c.graph.image b).mp j
  obtain ⟨x₀,y₀,k,h,rfl⟩ := (d.2.1 _).mp v
  obtain ⟨i₀,j₀,g,t,rfl⟩ := (d.2.1 _).mp n
  obtain ⟨a₁,a₂⟩ := c.unpack u
  obtain ⟨b₁,b₂⟩ := c.unpack m
  rw [c.graph_entry r u m,pair_lt d k h g t,c.ordered u,c.ordered m]
  constructor
  · intro w
    refine ⟨_,_,_,_,rfl,rfl,?_⟩
    rw [c.reflects b₁ a₁,c.reflects b₂ a₂]
    exact w.imp id (fun e => ⟨congrArg _ e.1,e.2⟩)
  rintro ⟨_,_,_,_,e,o,q⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) o
  rw [c.reflects b₁ a₁,c.reflects b₂ a₂] at q
  exact q.imp id (fun e => ⟨c.injective _ _ a₁ b₁ e.1,e.2⟩)

end IU13B2.Dyadic.InternalTree.Loom
