import ShuttleOnCountable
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem pair_label (M : Presentation O) (x y : V.obj) :
    ∃ N, ∀ {G}, ∀ g : Generic O G, g.name N = (extension M g).pair (g.name x) (g.name y) := by
  obtain ⟨N,u⟩ := V.cartesian (V.pair x y) M.carrier
  refine ⟨N,?_⟩
  intro G g
  let E := extension M g
  apply E.laws.ext
  intro z
  refine (g.members _ _).trans (Iff.trans ?_ (E.laws.pair_spec _ _ _).symm)
  constructor
  · rintro ⟨a,p,_,q,rfl⟩
    obtain ⟨b,r,k,_,e⟩ := (u _).mp q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ((V.laws.pair_spec _ _ _).mp k).imp (congrArg g.name) (congrArg g.name)
  obtain ⟨p,h⟩ := (to_meets M g).inhabited
  have i := (M.valid _).mpr (g.valid _ h)
  rintro (rfl|rfl)
  · exact ⟨_,_,h,(u _).mpr ⟨_,_,(V.laws.pair_spec x y x).mpr (.inl rfl),i,rfl⟩,rfl⟩
  exact ⟨_,_,h,(u _).mpr ⟨_,_,(V.laws.pair_spec x y y).mpr (.inr rfl),i,rfl⟩,rfl⟩

theorem ordered_label (M : Presentation O) (x y : V.obj) :
    ∃ N, ∀ {G}, ∀ g : Generic O G, g.name N = (extension M g).ordered (g.name x) (g.name y) := by
  obtain ⟨A,a⟩ := pair_label M x x
  obtain ⟨B,b⟩ := pair_label M x y
  obtain ⟨N,n⟩ := pair_label M A B
  refine ⟨N,?_⟩
  intro G g
  rw [n g,a g,b g]
  rfl

end IU13B2.Dyadic.InternalTree.Loom
