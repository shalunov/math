import RelaySceneFamily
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

def coScene (V : ZFCModel.{0}) (P : act V) :=
  ∃ n : Nat, ∃ W : V.obj → (Nat → V.obj) → (Fin n → V.obj) → Prop,
    (∀ (ρ : Nat → Nat) (κ : Fin n → Nat), scene V (fun π s => W π (s ∘ ρ) (s ∘ κ))) ∧
    ∀ π s, P π s ↔ ∀ t, realBlock V t → W π s t

def sigmaScene (V : ZFCModel.{0}) (P : act V) :=
  ∃ n : Nat, ∃ W : V.obj → (Nat → V.obj) → (Fin n → V.obj) → Prop,
    (∀ (ρ : Nat → Nat) (κ : Fin n → Nat), coScene V (fun π s => W π (s ∘ ρ) (s ∘ κ))) ∧
    ∀ π s, P π s ↔ ∃ t, realBlock V t ∧ W π s t

variable {P Q : act V}

theorem scene.co (p : scene V P) : coScene V P :=
  ⟨0,fun π s _ => P π s,fun ρ _ => p.shift ρ,fun _ _ =>
    ⟨fun h _ _ => h,fun h => h _ (realBlock.blank V 0)⟩⟩

theorem coScene.congr (p : coScene V P) (e : ∀ π s, P π s ↔ Q π s) : coScene V Q := by
  obtain ⟨n,W,h,w⟩ := p
  exact ⟨n,W,h,fun π s => (e π s).symm.trans (w π s)⟩

theorem coScene.shift (p : coScene V P) (ρ : Nat → Nat) :
    coScene V (fun π s => P π (s ∘ ρ)) := by
  obtain ⟨n,W,h,w⟩ := p
  exact ⟨n,fun π s t => W π (s ∘ ρ) t,fun σ κ => h (σ ∘ ρ) κ,fun _ _ => w _ _⟩

theorem coScene.both (p : coScene V P) (q : coScene V Q) :
    coScene V (fun π s => P π s ∧ Q π s) := by
  obtain ⟨n,U,h,x⟩ := p
  obtain ⟨m,W,j,y⟩ := q
  refine ⟨n+m,fun π s t => U π s (t ∘ Fin.castAdd m) ∧ W π s (t ∘ Fin.natAdd n),
    fun ρ κ => (h ρ (κ ∘ Fin.castAdd m)).both (j ρ (κ ∘ Fin.natAdd n)),?_⟩
  intro π s
  dsimp only
  rw [x,y,blockSplit (W := fun u v => U π s u ∧ W π s v) V]
  exact ⟨fun k _ _ a b => ⟨k.1 _ a,k.2 _ b⟩,
    fun k => ⟨fun u a => (k u _ a (realBlock.blank V m)).1,
      fun v b => (k _ v (realBlock.blank V n) b).2⟩⟩

theorem scene.thenCo (p : scene V P) (q : coScene V Q) :
    coScene V (fun π s => P π s → Q π s) := by
  obtain ⟨n,W,h,w⟩ := q
  refine ⟨n,fun π s t => P π s → W π s t,fun ρ κ => (p.shift ρ).imp (h ρ κ),?_⟩
  intro π s
  dsimp only
  rw [w]
  exact ⟨fun k t b a => k a t b,fun k a t b => k t b a⟩

theorem coScene.allReal {W : V.obj → (Nat → V.obj) → V.obj → Prop}
    (h : coScene V (fun π s => W π (fun j => s (j+1)) (s 0))) :
    coScene V (fun π s => ∀ x, V.mem x (C V) → W π s x) := by
  obtain ⟨n,U,u,k⟩ := h
  refine ⟨n+1,fun π s t => U π (push (t 0) s) (fun j => t j.succ),?_,?_⟩
  · intro ρ κ
    apply (u (push (κ 0) ρ) (fun j => κ j.succ)).congr
    intro π s
    have e : s ∘ push (κ 0) ρ = push (s (κ 0)) (s ∘ ρ) := by
      funext j; cases j <;> rfl
    rw [e]
    rfl
  intro π s
  constructor
  · exact fun f t m => (k π (push (t 0) s)).mp (f _ (m 0)) _ (fun _ => m _)
  intro f x b
  apply (k π (push x s)).mpr
  intro t m
  let v : Fin (n+1) → V.obj := Fin.cons x t
  have g : realBlock V v := by
    intro i
    cases i using Fin.cases with
    | zero => exact b
    | succ i => simpa only [v,Fin.cons_succ] using m i
  simpa only [v,Fin.cons_zero,Fin.cons_succ] using f v g

end IU13B2.Dyadic.InternalTree.Loom
