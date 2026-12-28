import ShuttleLiftType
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

def typeOver (V : ZFCModel.{0}) (s r : Nat → V.obj) :=
  ∀ φ : Formula, φ.holds V.mem s ↔ φ.holds V.mem r

theorem name_reselection (M : Presentation O) (g : Generic O G)
    (x y : V.obj) (s : Nat → V.obj)
    (t : ∀ p, V.mem p M.carrier → typeOver V (nameEnvironment M p x s) (nameEnvironment M p y s)) :
    typeOver (extension M g)
      (push (filterObj M g) (push ((checkInclusion M g).j x) (g.name ∘ s)))
      (push (filterObj M g) (push ((checkInclusion M g).j y) (g.name ∘ s))) := by
  intro φ
  rw [name_truth M g φ x s,name_truth M g φ y s]
  obtain ⟨θ,u⟩ := dOverNames V φ
  apply exists_congr
  intro p
  apply and_congr_right
  intro b
  have a := t p ((M.valid _).mpr (g.valid _ b)) θ
  rw [u,u] at a
  exact a

theorem named_type (M : Presentation O) (g : Generic O G)
    (φ₀ : SilverLanguage.Formula (Fin 2)) (d : signedGround M φ₀ τ γ α β₀ B q)
    (x y : V.obj) (s : Nat → V.obj)
    (t : ∀ p, V.mem p M.carrier →
      typeOver V (nameEnvironment M p x (push τ s)) (nameEnvironment M p y (push τ s))) :
    let E := extension M g
    let e := checkInclusion M g
    ∀ P L N δ, readsBundle E (e.j α) (e.j B) P L N δ →
      typeOver E (push (filterObj M g) (push (e.j x)
        (push (interpret E (filterObj M g) N) (g.name ∘ s))))
        (push (filterObj M g) (push (e.j y)
        (push (interpret E (filterObj M g) N) (g.name ∘ s)))) := by
  intro E e P L N δ r
  have w := name_reselection M g x y (push τ s) t
  erw [on_push g τ s] at w
  erw [((ground_read M φ₀ d g).2 _ _ _ _ r).2.2.2.2]
  exact w

end IU13B2.Dyadic.InternalTree.Loom
