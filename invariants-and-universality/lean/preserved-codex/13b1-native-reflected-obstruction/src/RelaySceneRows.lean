import RelaySceneValues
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

theorem constant_table (V : ZFCModel.{0}) (x : V.obj) :
    ∃ f, V.Map f (C V) (V.pair x x) ∧ ∀ t, V.mem t (C V) → V.app f t = x := by
  obtain ⟨_,r⟩ := V.relate (C V) (V.pair x x) (V.env x) (fun s => s 1 = s 2) (by int16410)
  exact select r (fun _ _ => ⟨x,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩)

abbrev act (V : ZFCModel.{0}) := V.obj → (Nat → V.obj) → Prop

structure scene (V : ZFCModel.{0}) (W : act V) : Prop where
  writes : Recordable V (fun s => W (s 0) (fun i => s (i+1)))
  shows : ∀ π, Grid V π → ∀ F : Nat → V.obj, (∀ i, BorelMap V (F i)) →
    Event V (fun t => W π (valuesAt V F t))

theorem scene.rows {W : act V} (h : scene V W) (π : V.obj)
    {F : Nat → V.obj} (m : ∀ i, BorelMap V (F i)) :
    ∃ R, V.Rel V.omega (C V) R (fun i t => W π (push i (valuesAt V F t))) := by
  obtain ⟨f,p,b⟩ := constant_table V π
  have y : ∀ j, ∃ D, V.Map (push f F j) (C V) D := by
    intro j
    cases j with
    | zero => exact ⟨_,p⟩
    | succ j => exact ⟨_,(m j).1⟩
  obtain ⟨R,l,v⟩ := (h.writes.withIndex (push 1 (push 0 (fun j => j+2)))).rows y
  refine ⟨R,l,?_⟩
  intro i t k u
  apply (v _ _ k u).trans
  let s := push i (valuesAt V (push f F) t)
  change W (V.app f t) (fun j => s (push 0 (fun j => j+2) j)) ↔ _
  have e : (fun j => s (push 0 (fun j => j+2) j)) = push i (valuesAt V F t) := by
    funext j
    cases j <;> rfl
  rw [e,b _ u]

end IU13B2.Dyadic.InternalTree.Loom
