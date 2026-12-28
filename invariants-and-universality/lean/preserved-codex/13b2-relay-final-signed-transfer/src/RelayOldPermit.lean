import RelayOldCut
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

theorem old_permit (it : Iteration V P L T D₀) (c : Cut V P i R) (d : Cut V P x U)
    (o : V.Ordinal x) (l : V.sub a x)
    {X Y : E.obj} (w : Residual V R a I e X) (m : Residual V U a I e Y)
    {p v : E.obj} (b : E.mem p X) (j : E.atPair p (e.j x) v) :
    ∃ t, E.mem t Y ∧ Bank13B2.Prefix E p (e.j x) t ∧ E.atPair (e.j T) t (E.ordered (e.j x) v) := by
  obtain ⟨q,⟨n,z,r,s⟩,rfl⟩ := (w _).mp b
  obtain ⟨y,t,g,h,rfl⟩ := old_entries e j
  obtain rfl := e.inj _ _ h
  obtain ⟨u,d₁,k,b₁⟩ := level_permit it c d o n g
  refine ⟨_,(m.old _).mpr ⟨d₁,z,r,below_prefix l k s⟩,prefix_image e k,?_⟩
  rw [← e.ordered]
  exact (e.graph _ _ _).mpr b₁

end IU13B2.Dyadic.InternalTree.Loom
