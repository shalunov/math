import RelayInternalSquare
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

theorem pack_tape (c : Collapse V H A U f l) (d : bothWays V A)
    (a : V.mem α A) (b : V.mem X A) (r : V.mem R A) (j : V.mem β₀ A) (z : V.mem g A)
    (w : Tape V α X R β₀ g) :
    Tape V (V.app f α) (V.app f X) (V.app f R) (V.app f β₀) (V.app f g) := by
  have t := pack_map c d z b j w.map w.onto
  refine ⟨shrink_square c a b r w.square,shrink_ordinal c j w.ord,t.map,t.onto,?_,?_⟩
  · intro x y k m e
    obtain ⟨x₀,i,u,rfl⟩ := (c.graph.image b).mp k
    obtain ⟨y₀,n,v,rfl⟩ := (c.graph.image b).mp m
    rw [t.eval _ i u,t.eval _ n v] at e
    exact congrArg _ (w.inj _ _ u v (c.injective _ _ (d.app w.map z i u) (d.app w.map z n v) e))
  intro x y k m
  obtain ⟨x₀,i,u,rfl⟩ := (c.graph.image b).mp k
  obtain ⟨y₀,n,_,rfl⟩ := (c.graph.image j).mp (pair_domain t.map m).2
  have e := (w.previous _ _ u ((c.graph_entry z i n).mp m)).2
  refine ⟨fun _ q _ => ⟨_,(t.map.2 _ q).2⟩,?_⟩
  intro v
  constructor
  · intro q
    obtain ⟨v₀,y₁,v₁,rfl⟩ := (c.graph.image n).mp q
    obtain ⟨j₀,u₁,w₁,z₁⟩ := (e _).mp v₁
    obtain ⟨j₂,i₂,q₂⟩ := d.2 _ _ z y₁ ⟨_,z₁⟩
    have x₂ : j₂ = j₀ := w.inj _ _ (pair_domain w.map q₂).1 u₁
      ((map_at w.map q₂).trans (map_at w.map z₁).symm)
    subst j₂
    exact ⟨_,(c.reflects i₂ b).mpr u₁,(c.graph_entry r i i₂).mpr w₁,
      (c.graph_entry z i₂ y₁).mpr z₁⟩
  rintro ⟨_,q₁,q₂,q₃⟩
  obtain ⟨_,y₁,v₁,rfl⟩ := (c.graph.image b).mp q₁
  obtain ⟨_,m₁,_,rfl⟩ := (c.graph.image j).mp (pair_domain t.map q₃).2
  exact (c.reflects m₁ n).mpr ((e _).mpr ⟨_,v₁,(c.graph_entry r i y₁).mp q₂,
    (c.graph_entry z y₁ m₁).mp q₃⟩)

end IU13B2.Dyadic.InternalTree.Loom
