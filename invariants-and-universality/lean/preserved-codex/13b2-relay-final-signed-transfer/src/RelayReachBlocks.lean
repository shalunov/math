import RelayReachQuantifier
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

theorem liftable.trivial : liftable (fun _ _ _ _ => True) :=
  liftable.bot.neg.congr fun _ _ _ _ => iff_true_intro not_false

theorem liftable.allFin {n : Nat}
    {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → Fin n → Prop}
    (u : ∀ i, liftable (fun K A d s => W K A d s i)) :
    liftable (fun K A d s => ∀ i, W K A d s i) := by
  induction n with
  | zero => exact liftable.trivial.congr (fun _ _ _ _ => ⟨fun _ i => Fin.elim0 i,fun _ => True.intro⟩)
  | succ n ih =>
    apply ((u 0).both (ih (W := fun K A d s i => W K A d s i.succ) (fun _ => u _))).congr
    intro K A d s
    exact Fin.forall_fin_succ.symm

theorem liftable.allList {l : List Formula}
    {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → Formula → Prop}
    (u : ∀ θ ∈ l, liftable (fun K A d s => W K A d s θ)) :
    liftable (fun K A d s => ∀ θ ∈ l, W K A d s θ) := by
  induction l with
  | nil => exact liftable.trivial.congr (fun _ _ _ _ => by simp)
  | cons θ l ih =>
    apply ((u _ List.mem_cons_self).both (ih (fun _ m => u _ (List.mem_cons_of_mem _ m)))).congr
    intro K A d s
    simp

theorem liftable.existsBlock {n : Nat}
    {W : (K : ZFCModel.{0}) → K.obj → K.obj → (Nat → K.obj) → (Fin n → K.obj) → Prop}
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat),
      liftable (fun K A d s => W K A d (s ∘ ρ) (s ∘ κ))) :
    liftable (fun K A d s => ∃ v : Fin n → K.obj, (∀ i, K.mem (v i) (C K)) ∧ W K A d s v) := by
  induction n with
  | zero =>
    apply (h id Fin.elim0).congr
    intro V A d s
    exact ⟨fun k => ⟨_,fun i => Fin.elim0 i,k⟩,
      fun ⟨v,_,k⟩ => (Subsingleton.elim v (s ∘ Fin.elim0)) ▸ k⟩
  | succ n ih =>
    have f : liftable (fun K A d s => ∃ x, K.mem x (C K) ∧
        ∃ v : Fin n → K.obj, (∀ i, K.mem (v i) (C K)) ∧ W K A d s (Fin.cons x v)) := by
      apply liftable.existsReal
      apply ih
      intro ρ κ
      apply (h (fun i => ρ (i+1)) (Fin.cons (ρ 0) κ)).congr
      intro V A d s
      have eq : s ∘ Fin.cons (ρ 0) κ = Fin.cons (s (ρ 0)) (s ∘ κ) := by
        funext j
        cases j using Fin.cases <;> rfl
      rw [eq]
      rfl
    apply f.congr
    intro V A d s
    constructor
    · rintro ⟨x,m,k,v,j⟩
      refine ⟨_,?_,j⟩
      intro i
      cases i using Fin.cases with
      | zero => exact m
      | succ i => simpa only [Fin.cons_succ] using v i
    rintro ⟨k,m,t⟩
    refine ⟨k 0,m 0,(fun i => k i.succ),fun _ => m _,?_⟩
    have e : Fin.cons (k 0) (fun i => k i.succ) = k := by
      funext i; cases i using Fin.cases <;> rfl
    rwa [e]

end IU13B2.Dyadic.InternalTree.Loom
