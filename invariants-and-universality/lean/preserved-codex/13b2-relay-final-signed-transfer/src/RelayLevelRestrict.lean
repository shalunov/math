import RelayLevelPair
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

theorem works_down (p₀ : levelWorks V X L Y K f g x z) (b : Cut V X i Q) (c : Cut V Y j R)
    (m : V.sub x i) (n : V.sub z j) : levelWorks V Q L R K f g x z := by
  obtain ⟨U,U',A,B,k,l,t⟩ := p₀
  exact ⟨U,U',A,B,cut_under b k m,cut_under c l n,t⟩

theorem residual_at (it : Iteration V P L T D₀) (d : Cut V P a Q) (l : V.mem a V.omegaTwo)
    (N : Presentation (internalOrder (cut_order it.orderOn d)))
    (b : Generic (internalOrder (cut_order it.orderOn d)) I) (u : Cut V P x U) (y : V.sub a x) :
    ∃ X, Residual V U a I (checkInclusion N b) X := by
  obtain ⟨_,t,k⟩ := residual_slice it d u y
  exact residual_set t l k (checkInclusion N b) (B := filterObj N b) (filter_mem N b) ((meeting_iff _).mp b)

theorem MatchedEnds.original (s : MatchedEnds V a f i j) (e : Inclusion V E)
    {x z : E.obj} (m : E.mem z (e.j i)) (l : E.atPair (e.j f) z x) :
    ∃ y, V.mem y i ∧ e.j y = z ∧ e.j (V.app f y) = x := by
  obtain ⟨y,t,n,rfl,rfl⟩ := old_entries e l
  exact ⟨y,(e.mem _ _).mp m,rfl,congrArg e.j (map_at s.map n)⟩

end IU13B2.Dyadic.InternalTree.Loom
