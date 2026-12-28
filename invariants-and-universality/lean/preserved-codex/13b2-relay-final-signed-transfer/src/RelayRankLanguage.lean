import RelayRankReflect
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

def scopeBy (j : Nat) (r : Nat → Nat) : Formula → Formula
  | .eq a b => .eq (r a) (r b)
  | .mem a b => .mem (r a) (r b)
  | .bot => .bot
  | .imp p q => .imp (scopeBy j r p) (scopeBy j r q)
  | .all p => .all (.imp (.mem 0 (j+1)) (scopeBy (j+1) (push 0 (fun i => r i + 1)) p))

theorem scope_by (φ : Formula) (j : Nat) (r : Nat → Nat) (t s : Nat → V.obj)
    (b : V.sub (t j) H) (a : ∀ i, t (r i) = s i) :
    Sat V H t (scopeBy j r φ) ↔ Sat V (t j) s φ := by
  induction φ generalizing j r t s with
  | eq _ _ | mem _ _ => simp only [scopeBy,Sat,a]
  | bot => exact Iff.rfl
  | imp p q h k => exact imp_congr (h _ _ _ _ b a) (k _ _ _ _ b a)
  | all p h =>
    have c (x : V.obj) : Sat V H (push x t)
        (scopeBy (j+1) (push 0 (fun i => r i + 1)) p) ↔ Sat V (t j) (push x s) p := by
      apply h (j+1) _ (push x t) (push x s) b
      rintro (_|i)
      · rfl
      exact a i
    exact ⟨fun v x u => (c x).mp (v x (b x u) u),fun v x _ u => (c x).mpr (v x u)⟩

def scopedFormula := scopeBy 0 (fun n => n + 1)

theorem scoped_sat (h : V.sub X H) (s : Nat → V.obj) (φ : Formula) :
    Sat V H (push X s) (scopedFormula φ) ↔ Sat V X s φ :=
  scope_by φ 0 _ (push X s) s h (fun _ => rfl)

theorem collapse_scoped (c : Collapse V H A U f l) (t : V.isTrans H) (m : V.mem X A)
    (i : scopedFormula φ ∈ l) (s : Nat → V.obj) (h : ∀ j, V.mem (s j) A) :
    Sat V (V.app f X) (fun i => V.app f (s i)) φ ↔ Sat V X s φ := by
  have d := c.transitive _ (c.maps.1.2 _ m).1
  have r := t _ (c.hull.inside _ m)
  have k := c.elementary i (push X s) (by rintro (_|n); exact m; exact h n)
  have e : (fun i => V.app f (push X s i)) = push (V.app f X) (fun i => V.app f (s i)) := by
    funext n; cases n <;> rfl
  rw [e] at k
  exact (scoped_sat d _ φ).symm.trans (k.trans (scoped_sat r s φ))

end IU13B2.Dyadic.InternalTree.Loom
