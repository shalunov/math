import RelayRangeSigned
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

def tagParameters {V : ZFCModel.{0}} (z a b c d : V.obj) (e : Plate V) (n : V.obj) :=
  push z (push a (push b (push c (push d (push e.r (push e.D (push e.p
    (push e.l (push n (readWindow e.s))))))))))

def mapPlate (e : Inclusion V E) (m : Plate V) : Plate E :=
  ⟨e.j m.r,e.j m.D,e.j m.p,e.j m.l,e.j ∘ m.s⟩

theorem tagParameters.map (e : Inclusion V E) (z a b c d : V.obj) (m : Plate V) (n : V.obj) :
    e.j ∘ tagParameters z a b c d m n =
      tagParameters (e.j z) (e.j a) (e.j b) (e.j c) (e.j d) (mapPlate e m) (e.j n) := by
  have mp (x : V.obj) (t : Nat → V.obj) : e.j ∘ push x t = push (e.j x) (e.j ∘ t) := by
    funext j
    cases j <;> rfl
  simp only [tagParameters,mp,mapPlate,window_map]

theorem tagParameters.real {m : Plate V} (a₀ : V.mem z (C V)) (a₁ : V.mem a (C V))
    (a₂ : V.mem b (C V)) (a₃ : V.mem c (C V)) (a₄ : V.mem d (C V))
    (a₅ : V.mem m.r (C V)) (a₆ : V.mem m.D (C V)) (a₇ : V.mem m.p V.omega)
    (a₈ : V.mem m.l V.omega) (a₉ : V.mem n V.omega) (t : ∀ i, V.mem (m.s i) V.omega) :
    ∀ j, V.mem (tagParameters z a b c d m n j) (C V) :=
  in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (in_push _
    (in_push _ (in_push _ (in_push (readWindow m.s)
      (window_valid (J := fun x => V.mem x (C V)) (fun i => digit_is_real (t i)))
      (digit_is_real a₉)) (digit_is_real a₈)) (digit_is_real a₇)) a₆) a₅) a₄) a₃) a₂) a₁) a₀

theorem tagParameters.restore {m : Plate V} (h : V.mem m.D (C V))
    (A π z a b c d n : V.obj) (mode β : Prop) :
    classifies mode β V A π (tagParameters z a b c d m n) ↔
      ∀ x y, V.mem x (C V) → V.mem y (C V) →
        ((V.atPair A x y ↔ β) ↔ mountedSign V π z a b c d m n mode x y β) := by
  let s := tagParameters z a b c d m n
  have t : plateAt V s 5 6 7 8 (fun i => i.val+10) = m := by
    have k : s ∘ (fun i : Fin 24 => i.val+10) = m.s := by
      funext i
      change readWindow m.s i.val = m.s i
      simp only [readWindow,dite_eq_left i.isLt]
    unfold plateAt
    rw [k]
    rfl
  unfold classifies
  rw [t]
  exact ⟨fun u x y i j => (u x i y j).trans (limitedSign_iff h _ _ _ _ _ _ _ _ _ _ _),
    fun u x i y j => (u x y i j).trans (limitedSign_iff h _ _ _ _ _ _ _ _ _ _ _).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
