import RelayPostReturned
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


theorem localJoint.drop (m : localJoint V Y W X P Q T L) (h : V.mem p P)
    (y : PairOK W s H) : V.mem (V.ordered p (V.ordered s V.empty)) T := by
  obtain ⟨S,d⟩ := valid_stems_exist W
  have t := valid_inside m.1.model d ((d _).mpr ⟨y.1,y.2.2⟩)
  have b : V.mem (V.ordered s V.empty) Q := (m.2.1 _).mpr
    ⟨m.1.model.ordered t m.1.model.empty,(stock_pair _ _ _).mpr
      ⟨y.1,(empty_stock W).2.1,y.2.2⟩⟩
  refine (m.2.2.2.2.2.1 _).mpr ⟨_,h,_,b,rfl,?_⟩
  intro x u e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact fun _ z => (V.laws.empty_spec _ z).elim

theorem localJoint.triple (m : localJoint V Y W X P Q T L)
    (v : V.mem t T) : Triple W t := by
  obtain ⟨p,x,y,b,rfl,k⟩ := (m.2.2.2.2.2.1 _).mp v
  obtain ⟨s,H,z,rfl⟩ := split_stock W ((m.2.1 _).mp b).2
  exact (triple_iff W _ _ _).mpr
    ⟨((pres V).valid _).mp (m.1.sub _ x),z,k _ _ rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
