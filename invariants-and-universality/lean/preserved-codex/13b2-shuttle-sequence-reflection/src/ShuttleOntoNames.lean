import ShuttleTwoNames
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

def readAll (M : Presentation O) (φ₀ : SilverLanguage.Formula (Fin 2))
    (E : ZFCModel.{0}) (e : V.obj → E.obj) (F H Q R : E.obj) :=
  ∀ x a, E.Ordinal a → ∃ τ γ α β₀ B s,
    V.Ordinal γ ∧ e γ = a ∧ signedGround M φ₀ τ γ α β₀ B s ∧
      twiceRead E (e α) (e B) F H (e M.carrier) (e M.edges) Q R a x

theorem transfer_tower (M : Presentation O) (g : Generic O G)
    {O' : IU11121.Forcing.Order (extension M g).toSets} {I' : Set (extension M g).obj}
    (N : Presentation O') (h : Generic O' I')
    (φ₀ : SilverLanguage.Formula (Fin 2)) (h₀ : silverHolds V (silverEvery φ₀))
    (i : Inclusion (extension N h) E) (t : Function.Surjective i.j) :
    let j := checkInclusion M g
    let k := checkInclusion N h
    readAll M φ₀ E (fun x => i.j (k.j (j.j x))) (i.j (k.j (filterObj M g)))
      (i.j (filterObj N h)) (i.j (k.j N.carrier)) (i.j (k.j N.edges)) := by
  intro j k x a o
  obtain ⟨r,_,d⟩ := iso_inverse i t
  obtain ⟨τ,γ,α,β₀,B,s,q,w,v,u⟩ := tower_parameter M g N h φ₀ h₀ (r.j x) (r.j a) (ordinal_up r o)
  refine ⟨τ,γ,α,β₀,B,s,q,(congrArg i.j w).trans (d a),v,?_⟩
  have z := twice_up u i
  rw [d,d] at z
  exact z

end IU13B2.Dyadic.InternalTree.Loom
