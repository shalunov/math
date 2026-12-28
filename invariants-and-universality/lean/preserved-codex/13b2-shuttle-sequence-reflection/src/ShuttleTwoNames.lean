import ShuttleSecondRead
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

theorem tower_parameter (M : Presentation O) (g : Generic O G)
    {O' : IU11121.Forcing.Order (extension M g).toSets} {I' : Set (extension M g).obj}
    (N : Presentation O') (h : Generic O' I')
    (φ₀ : SilverLanguage.Formula (Fin 2)) (h₀ : silverHolds V (silverEvery φ₀))
    (x a : (extension N h).obj) (o : (extension N h).Ordinal a) :
    let j := checkInclusion M g
    let k := checkInclusion N h
    ∃ τ γ α β₀ B s, V.Ordinal γ ∧ k.j (j.j γ) = a ∧ signedGround M φ₀ τ γ α β₀ B s ∧
      twiceRead (extension N h) (k.j (j.j α)) (k.j (j.j B)) (k.j (filterObj M g))
        (filterObj N h) (k.j (j.j M.carrier)) (k.j (j.j M.edges)) (k.j N.carrier) (k.j N.edges) a x := by
  intro j k
  obtain ⟨σ,rfl⟩ := as_name h x
  obtain ⟨a',q,rfl⟩ := old_heights N h o
  obtain ⟨τ,γ,α,β₀,B,s,t,r,v,y,u,_⟩ :=
    decoded_parameter M g φ₀ h₀ (bundle (extension M g) N.carrier N.edges σ a') a' q
  refine ⟨τ,γ,α,β₀,B,s,r,congrArg k.j v,y,_,_,bundle_up u k,?_,interpret_name N h σ⟩
  refine ((interpret_lift k (filterObj M g) (j.j τ)).symm.trans
    (congrArg k.j ((interpret_name M g τ).trans t))).trans ?_
  unfold bundle
  exact (k.ordered _ _).trans (congrArg₂ (extension N h).ordered (k.ordered _ _) (k.ordered _ _))

end IU13B2.Dyadic.InternalTree.Loom
