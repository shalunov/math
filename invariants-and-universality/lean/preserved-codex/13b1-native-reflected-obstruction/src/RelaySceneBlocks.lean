import RelaySceneProject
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

theorem coScene.allBlock {n : Nat}
    {W : V.obj → (Nat → V.obj) → (Fin n → V.obj) → Prop}
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat),
      coScene V (fun π s => W π (s ∘ ρ) (s ∘ κ))) :
    coScene V (fun π s => ∀ v : Fin n → V.obj, (∀ i, V.mem (v i) (C V)) → W π s v) := by
  induction n with
  | zero =>
    apply (h id Fin.elim0).congr
    intro π s
    exact ⟨fun k v _ => (Subsingleton.elim (s ∘ Fin.elim0) v) ▸ k,
      fun k => k _ (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    have f : coScene V (fun π s => ∀ x, V.mem x (C V) →
        ∀ v : Fin n → V.obj, (∀ i, V.mem (v i) (C V)) → W π s (Fin.cons x v)) := by
      apply coScene.allReal
      apply ih
      intro ρ κ
      apply (h (fun i => ρ (i+1)) (Fin.cons (ρ 0) κ)).congr
      intro π s
      have eq : s ∘ Fin.cons (ρ 0) κ = Fin.cons (s (ρ 0)) (s ∘ κ) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [eq]
      rfl
    apply f.congr
    intro π s
    have e (k : Fin (n+1) → V.obj) : Fin.cons (k 0) (fun i => k i.succ) = k := by
      funext i; cases i using Fin.cases <;> rfl
    have p (x : V.obj) (m : V.mem x (C V)) (k : Fin n → V.obj) (t : realBlock V k) :
        realBlock V (Fin.cons x k) := by
      intro i
      cases i using Fin.cases with
      | zero => exact m
      | succ i => simpa only [Fin.cons_succ] using t i
    constructor
    · intro a k m
      have u := a (k 0) (m 0) (fun i => k i.succ) (fun i => m _)
      rwa [e] at u
    exact fun a x m k t => a _ (p x m k t)

theorem sigmaScene.someBlock {n : Nat}
    {W : V.obj → (Nat → V.obj) → (Fin n → V.obj) → Prop}
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat),
      sigmaScene V (fun π s => W π (s ∘ ρ) (s ∘ κ))) :
    sigmaScene V (fun π s => ∃ v : Fin n → V.obj, (∀ i, V.mem (v i) (C V)) ∧ W π s v) := by
  induction n with
  | zero =>
    apply (h id Fin.elim0).congr
    intro π s
    exact ⟨fun k => ⟨_,fun i => Fin.elim0 i,k⟩,
      fun ⟨v,_,k⟩ => (Subsingleton.elim v (s ∘ Fin.elim0)) ▸ k⟩
  | succ n ih =>
    have f : sigmaScene V (fun π s => ∃ x, V.mem x (C V) ∧
        ∃ v : Fin n → V.obj, (∀ i, V.mem (v i) (C V)) ∧ W π s (Fin.cons x v)) := by
      apply sigmaScene.someReal
      apply ih
      intro ρ κ
      apply (h (fun i => ρ (i+1)) (Fin.cons (ρ 0) κ)).congr
      intro π s
      have eq : s ∘ Fin.cons (ρ 0) κ = Fin.cons (s (ρ 0)) (s ∘ κ) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [eq]
      rfl
    apply f.congr
    intro π s
    have e (k : Fin (n+1) → V.obj) : Fin.cons (k 0) (fun i => k i.succ) = k := by
      funext i; cases i using Fin.cases <;> rfl
    have p (x : V.obj) (m : V.mem x (C V)) (k : Fin n → V.obj) (t : realBlock V k) :
        realBlock V (Fin.cons x k) := by
      intro i
      cases i using Fin.cases with
      | zero => exact m
      | succ i => simpa only [Fin.cons_succ] using t i
    constructor
    · rintro ⟨x,m,k,t,z⟩
      exact ⟨_,p x m k t,z⟩
    rintro ⟨k,m,t⟩
    exact ⟨k 0,m 0,(fun i => k i.succ),fun _ => m _,by rwa [e]⟩

end IU13B2.Dyadic.InternalTree.Loom
