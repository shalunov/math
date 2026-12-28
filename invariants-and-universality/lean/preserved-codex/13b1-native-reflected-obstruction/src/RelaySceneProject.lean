import RelaySceneUniversal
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

variable {P Q : act V}

theorem coScene.project (h : coScene V P) : sigmaScene V P :=
  ⟨0,fun π s _ => P π s,fun ρ _ => h.shift ρ,fun _ _ =>
    ⟨fun k => ⟨_,realBlock.blank V 0,k⟩,fun ⟨_,_,k⟩ => k⟩⟩

theorem sigmaScene.congr (p : sigmaScene V P) (e : ∀ π s, P π s ↔ Q π s) : sigmaScene V Q := by
  obtain ⟨n,W,h,w⟩ := p
  exact ⟨n,W,h,fun π s => (e π s).symm.trans (w π s)⟩

theorem sigmaScene.both (p : sigmaScene V P) (q : sigmaScene V Q) :
    sigmaScene V (fun π s => P π s ∧ Q π s) := by
  obtain ⟨n,U,h,x⟩ := p
  obtain ⟨m,W,j,y⟩ := q
  refine ⟨n+m,fun π s t => U π s (t ∘ Fin.castAdd m) ∧ W π s (t ∘ Fin.natAdd n),
    fun ρ κ => (h ρ (κ ∘ Fin.castAdd m)).both (j ρ (κ ∘ Fin.natAdd n)),?_⟩
  intro π s
  dsimp only
  rw [x,y]
  constructor
  · rintro ⟨⟨u,a,v⟩,w,b,z⟩
    refine ⟨_,a.append b,?_⟩
    rw [show Fin.append u w ∘ Fin.castAdd m = u from funext (Fin.append_left u w),
      show Fin.append u w ∘ Fin.natAdd n = w from funext (Fin.append_right u w)]
    exact ⟨v,z⟩
  rintro ⟨t,b,v,z⟩
  exact ⟨⟨_,fun _ => b _,v⟩,_,fun _ => b _,z⟩

theorem sigmaScene.someReal {W : V.obj → (Nat → V.obj) → V.obj → Prop}
    (h : sigmaScene V (fun π s => W π (fun j => s (j+1)) (s 0))) :
    sigmaScene V (fun π s => ∃ x, V.mem x (C V) ∧ W π s x) := by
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
  · rintro ⟨x,b,y⟩
    obtain ⟨t,m,a⟩ := (k π (push x s)).mp y
    let v : Fin (n+1) → V.obj := Fin.cons x t
    have g : realBlock V v := by
      intro i
      cases i using Fin.cases with
      | zero => exact b
      | succ i => simpa only [v,Fin.cons_succ] using m i
    exact ⟨v,g,by simpa only [v,Fin.cons_zero,Fin.cons_succ] using a⟩
  rintro ⟨t,m,p⟩
  exact ⟨t 0,m 0,(k π (push (t 0) s)).mpr ⟨_,fun _ => m _,p⟩⟩

theorem sigmaScene.allowed {W : V.obj → (Nat → V.obj) → V.obj → Prop}
    (b : ∀ π s x, W π s x → V.mem x (C V))
    (h : sigmaScene V (fun π s => W π (fun j => s (j+1)) (s 0))) :
    sigmaScene V (fun π s => ∃ x, W π s x) := by
  apply (sigmaScene.someReal (W := W) h).congr
  exact fun _ _ => ⟨fun ⟨x,_,k⟩ => ⟨x,k⟩,fun ⟨x,k⟩ => ⟨x,b _ _ _ k,k⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
