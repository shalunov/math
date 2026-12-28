import RelayFallenActual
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

open IU11121.Hull

theorem sampled_below (M : Presentation O) (g₀ : Generic O G)
    (u : finiteSlots r₀) (k : Count V S) (t : V.isTrans S)
    (v : ∀ j, V.sub (r₀ j) S) (h : evaluated M g₀ φ r₀) :
    ∃ Y B, V.isTrans Y ∧ V.mem B Y ∧ V.mem V.omega Y ∧ (∀ j, V.mem (r₀ j) Y) ∧
      Sat V Y (push B (push V.omega r₀)) φ := by
  obtain ⟨X,A,U,f,B,Y,c,z,a,tr,sub,b,o,r⟩ := sampled_actual M g₀ u k h
  have eq : V.app f ∘ r₀ = r₀ := funext fun j => Collapse.identity_below c.c t z (a _) (v j)
  unfold sampled at r
  rw [eq] at r
  refine ⟨Y,B,tr,b,o,?_,r⟩
  intro j
  rw [←congrFun eq j]
  exact sub _ (c.c.maps.1.2 _ (a _)).1

theorem negative_below (M : Presentation O) (g₀ : Generic O G)
    (u : finiteSlots r₀) (k : Count V U) (t : V.isTrans U)
    (p₀ : V.mem P U) (l : V.mem L U) (v : V.mem q U)
    (a : V.mem i U) (b : ∀ j, V.mem (r₀ j) U)
    (h : evaluated M g₀ (negCode φ) (decisionSlots U P L q i r₀)) :
    ∃ B Y g, negReading V φ U P L q i r₀ B Y g := by
  have d (n) : V.sub (decisionSlots U P L q i r₀ n) U := by
    rcases n with _|(_|(_|(_|(_|j))))
    · exact fun _ x => x
    · exact t _ p₀
    · exact t _ l
    · exact t _ v
    · exact t _ a
    exact t _ (b j)
  obtain ⟨Y,B,tr,m,n,w,z⟩ := sampled_below M g₀ (u.decision _ _ _ _ _) k t d h
  obtain ⟨B',_,Y',_,g,_,x⟩ := ((ciNegative φ).choose_spec V Y tr _
    (in_push _ (in_push _ w n) m)).mp z
  exact ⟨B',Y',g,x⟩

end IU13B2.Dyadic.InternalTree.Loom
