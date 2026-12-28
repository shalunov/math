import RelayForks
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

def envelope (V : ZFCModel.{0}) (A R L : V.obj) (Y : Set V.obj) :=
  {p | V.mem p A ∧ V.mem p R ∧ ∃ q ∈ Y, V.atPair L q p}

theorem envelope_local (c : Collapse V H A U f forms) (h : Universe V k χ H)
    (l : ∀ φ ∈ asks ciForkSet, φ ∈ forms)
    (i : V.mem R A) (j : V.mem L A) (o : OrderOn V R L)
    (y : ∀ x ∈ I, V.mem x A ∧ V.mem x R)
    (d : Hits V R L A I) (b : ∀ p ∈ I, ∀ q ∈ I, Bank13B2.common V R L p q) :
    LocalFilter V R L A (envelope V A R L I) := by
  have sub (p) (m : p ∈ I) : p ∈ envelope V A R L I :=
    ⟨(y _ m).1,(y _ m).2,_,m,o.refl _ (y _ m).2⟩
  refine ⟨fun _ m => ⟨m.1,m.2.1⟩,?_,?_,?_,?_⟩
  · obtain ⟨_,m,_⟩ := d _ i ⟨fun _ u => u,fun _ u => ⟨_,u,o.refl _ u⟩⟩
    exact ⟨_,sub _ m⟩
  · rintro p ⟨_,x,_,m,e⟩ q a u g
    exact ⟨a,u,_,m,o.transitive _ _ _ (y _ m).2 x u e g⟩
  · rintro p ⟨_,x,_,m,e⟩ q ⟨_,w,_,v,u⟩
    obtain ⟨_,t,z⟩ := old_fork c h l i j (y _ m).1 (y _ v).1
    obtain ⟨_,r,_,s⟩ := d _ t (fork_is_dense o (y _ m).2 z)
    obtain ⟨a,g,k⟩ := (z _).mp s
    exact ⟨_,sub _ r,o.transitive _ _ _ a (y _ m).2 x (g.resolve_right (not_not.mpr (b _ r _ m))) e,
      o.transitive _ _ _ a (y _ v).2 w (k.resolve_right (not_not.mpr (b _ r _ v))) u⟩
  · intro X x a
    obtain ⟨_,r,s⟩ := d _ x a
    exact ⟨_,sub _ r,s⟩

end IU13B2.Dyadic.InternalTree.Loom
