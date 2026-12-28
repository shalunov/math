import RelayInternalTape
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

theorem pack_mark (c : Collapse V H A U f l) (d : bothWays V A)
    (a : V.mem α A) (b : V.mem X A) (r : V.mem R A) (j : V.mem β₀ A) (z : V.mem g A)
    (u : V.mem B A) (v : V.mem T A) (n : V.mem N A) (h : V.mem x A)
    (w : Marked V α X R β₀ g B T N x) :
    Marked V (V.app f α) (V.app f X) (V.app f R) (V.app f β₀) (V.app f g)
      (V.app f B) (V.app f T) (V.app f N) (V.app f x) := by
  have t := pack_map c d n a v w.map w.total
  have y := pack_map c d z b j w.addresses.map w.addresses.onto
  refine ⟨pack_tape c d a b r j z w.addresses,shrink_sub c u j w.bounded,
    shrink_trans c v w.trans,(c.reflects h v).mpr w.root,t.map,t.onto,?_⟩
  intro i l m k
  obtain ⟨i₀,i₁,i₂,rfl⟩ := (c.graph.image a).mp m
  obtain ⟨j₀,j₁,j₂,rfl⟩ := (c.graph.image a).mp k
  have s := c.hull.pairs _ _ i₁ j₁
  have e := (w.addresses.square.2.1 _).mpr ⟨_,_,i₂,j₂,rfl⟩
  have fi := d.app w.map n i₁ i₂
  rw [←c.ordered s,y.eval _ s e,t.eval _ i₁ i₂,t.eval _ j₁ j₂,
    c.reflects (d.app w.addresses.map z s e) u,c.reflects fi (d.app w.map n j₁ j₂),
    w.bit _ _ i₂ j₂]
  exact or_congr Iff.rfl (and_congr ⟨congrArg _,c.injective _ _ i₁ j₁⟩
    ⟨congrArg _,c.injective _ _ fi h⟩)

theorem pack_bundle (c : Collapse V H A U f l) (a : V.mem P A) (b : V.mem L A)
    (x : V.mem τ A) (y : V.mem γ A) :
    V.mem (bundle V P L τ γ) A ∧
      V.app f (bundle V P L τ γ) =
        bundle V (V.app f P) (V.app f L) (V.app f τ) (V.app f γ) := by
  have i := c.hull.pairs _ _ a b
  have j := c.hull.pairs _ _ x y
  have h := c.hull.pairs _ _ i j
  exact ⟨h,by unfold bundle; rw [c.ordered h,c.ordered i,c.ordered j]⟩

end IU13B2.Dyadic.InternalTree.Loom
