import RelayRankMinimal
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

variable {Λ : V.obj → V.obj → Prop}

def poolOf (V : ZFCModel.{0}) (Λ : V.obj → V.obj → Prop) (S H : V.obj) :=
  ∀ x, V.mem x H ↔ ∃ n X, V.mem n V.omega ∧ firstArrival V Λ S V.omega V.empty n X ∧ V.mem x X

theorem rank_pool (w : stepCoded V Λ) (t : ∀ X, ∃ Y, bankLevel V Y ∧ Λ X Y) (S : V.obj) :
    ∃ H, poolOf V Λ S H := by
  obtain ⟨φ,h⟩ := first_def w 2 3 4 1 0
  let r := push S (push V.omega (V.env V.empty))
  have read (n X) : φ.holds V.mem (push X (push n r)) ↔ firstArrival V Λ S V.omega V.empty n X := h _
  obtain ⟨U,u⟩ := V.laws.replacement φ r V.omega (by
    intro n m
    obtain ⟨_,d⟩ := arrived_all w t S m
    obtain ⟨Y,q,l⟩ := first_arrival w d
    exact ⟨Y,(read _ _).mpr q,fun X k => l X ((read _ _).mp k)⟩)
  refine ⟨V.sUnion U,?_⟩
  intro x
  refine (V.laws.union_spec U x).trans ?_
  constructor
  · rintro ⟨Y,j,b⟩
    obtain ⟨n,m,v⟩ := (u _).mp j
    exact ⟨n,Y,m,(read n _).mp v,b⟩
  rintro ⟨n,Y,m,v,b⟩
  exact ⟨Y,(u _).mpr ⟨n,m,(read n _).mpr v⟩,b⟩

theorem poolOf.transitive (p : poolOf V Λ S H) : V.isTrans H := by
  intro x m y n
  obtain ⟨i,X,k,h,d⟩ := (p x).mp m
  exact (p y).mpr ⟨i,X,k,h,h.1.bank.transitive _ d _ n⟩

theorem poolOf.includes (p : poolOf V Λ S H)
    (w : stepCoded V Λ) : V.sub S H := by
  obtain ⟨_,r⟩ := arrived_start V Λ S
  obtain ⟨Y,q,_⟩ := first_arrival w r
  exact fun x m => (p x).mpr ⟨_,Y,V.laws.infinity.1.1,q,q.1.origin _ m⟩

end IU13B2.Dyadic.InternalTree.Loom
