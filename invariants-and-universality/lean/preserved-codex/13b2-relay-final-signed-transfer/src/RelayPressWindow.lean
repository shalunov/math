import RelayPressBinders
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

open IU13B1.Reflection

variable {J J' : (Nat → V.obj) → Prop}

theorem Recordable.relate (h : Recordable V J) (A B : V.obj) (s : Nat → V.obj) :
    ∃ R, V.Rel A B R (fun x y => J (push x (push y s))) := by
  obtain ⟨φ,n⟩ := h
  let ρ := push 2 (push 3 (push 4 (push 5 (push 6 (push 0 (push 1 (fun i => i+7)))))))
  let r := IU11121.Extension.rename ρ φ
  have f : V.D (fun t => r.holds V.mem (push (t 0) (push (t 1) (fun i => t (i+5))))) := by
    let l := push 0 (push 1 (fun i => i+5))
    refine ⟨IU11121.Extension.rename l r,fun s => (renamed _ s l r).trans ?_⟩
    have e : s ∘ l = push (s 0) (push (s 1) (fun i => s (i+5))) := by
      funext n; rcases n with _|(_|_) <;> rfl
    rw [e]
  obtain ⟨R,m,l⟩ := V.relate A B (probesEnv V s) (fun t => r.holds V.mem t) f
  refine ⟨_,m,?_⟩
  intro x y i j
  apply (l _ _ i j).trans
  apply (renamed _ _ ρ φ).trans
  have e : push x (push y (probesEnv V s)) ∘ ρ = probesEnv V (push x (push y s)) := by
    funext n
    rcases n with _|(_|(_|(_|(_|(_|(_|n)))))) <;> rfl
  rw [e,n]

theorem Recordable.tuple {n : Nat} {U : (Nat → V.obj) → (Fin n → V.obj) → Prop}
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat), Recordable V (fun s => U (s ∘ ρ) (s ∘ κ))) :
    Recordable V (fun s => ∃ k, U s k) := by
  induction n with
  | zero =>
    apply (h id Fin.elim0).congr
    intro s
    exact ⟨fun b => ⟨_,b⟩,fun ⟨k,w⟩ => (Subsingleton.elim k (s ∘ Fin.elim0)) ▸ w⟩
  | succ n ih =>
    have d : Recordable V (fun s => ∃ x, ∃ k : Fin n → V.obj, U s (Fin.cons x k)) := by
      apply Recordable.some
      apply ih
      intro ρ κ
      apply (h (fun i => ρ (i+1)) (Fin.cons (ρ 0) κ)).congr
      intro s
      have eq : s ∘ Fin.cons (ρ 0) κ = Fin.cons (s (ρ 0)) (s ∘ κ) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [eq]
      rfl
    apply d.congr
    intro s
    constructor
    · rintro ⟨x,k,j⟩
      exact ⟨_,j⟩
    rintro ⟨k,m⟩
    refine ⟨k 0,fun i => k i.succ,?_⟩
    have e : Fin.cons (k 0) (fun i => k i.succ) = k := by
      funext i; cases i using Fin.cases <;> rfl
    rwa [e]

end IU13B2.Dyadic.InternalTree.Loom
