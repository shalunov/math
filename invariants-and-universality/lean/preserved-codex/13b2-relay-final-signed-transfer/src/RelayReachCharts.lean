import RelayReachReflect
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

def charted (V : ZFCModel.{0}) (W : (Nat → V.obj) → Prop) (n : Nat) (r : Nat → V.obj) :=
  ∃ π, Grid V π ∧ gridBits V (r (n+3)) π (r 1) ∧
    W (push (r (n+2)) (push π (push (r 0) (fun i => r (i+2)))))

theorem Recordable.chartedTest {W : (Nat → V.obj) → Prop} (r : Recordable V W) (n : Nat) :
    Recordable V (charted V W n) := by
  unfold charted
  apply Recordable.some
  apply Recordable.both (Recordable.grid V 0)
  apply Recordable.both (Recordable.gridBits V (n+4) 0 2)
  apply (r.withIndex (push (n+3) (push 0 (push 1 (fun i => i+3))))).congr
  intro s
  have eq : s ∘ push (n+3) (push 0 (push 1 (fun i => i+3))) =
      push (s (n+3)) (push (s 0) (push (s 1) (fun i => s (i+3)))) := by
    funext i
    rcases i with _|(_|(_|i)) <;> rfl
  rw [eq]

theorem charted_iff {W : (Nat → V.obj) → Prop} {n : Nat}
    (q : ∀ s t : Nat → V.obj, (∀ i, i < n → s i = t i) → (W s ↔ W t))
    (g : Grid V π) (d : Grid V f) (b : gridBits V π f t) (A x : V.obj) (s : Nat → V.obj) :
    charted V W n (push x (tack (push A (V.env π))
      (Fin.cons t (fun i : Fin n => s i.val)))) ↔ W (push A (push f (push x s))) := by
  rw [tack_step]
  let tail := tack (push A (V.env π)) (fun i : Fin n => s i.val)
  have eq : tail n = A := by simp [tail,tack,push]
  have eq' : tail (n+1) = π := by simp [tail,tack,push,ZFCModel.env]
  have k : W (push A (push f (push x tail))) ↔ W (push A (push f (push x s))) := by
    apply q
    intro i u
    rcases i with _|(_|(_|i))
    · rfl
    · rfl
    · rfl
    change tail i = s i
    unfold tail tack
    rw [dite_eq_left (by omega)]
  change (∃ p, Grid V p ∧ gridBits V (tail (n+1)) p t ∧
    W (push (tail n) (push p (push x tail)))) ↔ _
  rw [eq,eq']
  constructor
  · rintro ⟨p,u,v,a⟩
    obtain rfl := gridBits.unique g d u b v
    exact k.mp a
  exact fun v => ⟨f,d,b,k.mpr v⟩

end IU13B2.Dyadic.InternalTree.Loom
