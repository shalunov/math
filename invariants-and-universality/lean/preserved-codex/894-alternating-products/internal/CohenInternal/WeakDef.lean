import CohenInternal.Pair
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

variable {X₁ X₂ : Γ → Real M}

def Avoid (W R : Real M) := ∀ i, ∃ j, ¬OpenAt W (cp i j) R

theorem avoidD (w : RV C X₁) (r : RV C X₂) :
    D C (fun z => Avoid (X₁ z) (X₂ z)) := by
  apply D.allN
  apply D.exN
  exact (openD w.up.up ((Num.norm (V.last C)).up.cp (Num.norm (V.last C.up))) r.up.up).neg

theorem smallD (w : RV C X₁) : D C (fun z => ∀ k, Thin (Avoid (X₁ z)) k) := by
  apply D.allN
  apply D.exR
  let y := RV.view (V.last C.up)
  let i := (Num.norm (V.last C)).up
  apply D.and (boundD y i)
  apply allR
  let r := RV.view (V.last C.up.up)
  exact (avoidD w.up.up.up r).imp (openD y.up i.up r)

theorem weak_iff (B R : Real M) :
    WeakThree B R ↔ ∀ (f : M.obj) (W : Real M), Computes (bit B) (val M f) →
      Enumerates (val M f) W → (∀ k, Thin (Avoid W) k) → ¬Avoid W R := by
  constructor
  · intro h f W t q
    exact h (Avoid W) ⟨_,_,t,q,fun _ => Iff.rfl⟩
  rintro h E ⟨v,W,b,u,s⟩ d g
  obtain ⟨f,t⟩ := b.1
  have a := h f W
  rw [t.fun_eq] at a
  exact a b u (fun k => (d k).sub fun r z => (s r).mpr z) ((s _).mp g)

theorem weakD (b : RV C X₁) (r : RV C X₂) :
    D C (fun z => WeakThree (X₁ z) (X₂ z)) := by
  apply D.congr _ fun _ => (weak_iff _ _).symm
  apply D.all
  apply allR
  let f := (FnV.rd (V.last C)).up
  let w := RV.view (V.last C.up)
  exact (D.comp b.up.up.bit f).imp ((enumeratesD f w).imp
    ((smallD w).imp (avoidD w r.up.up).neg))

theorem weak_section (B : Real M) :
    ∃ E : M.obj, M.sub E (M.power M.omega) ∧
      ∀ r : Real M, M.mem r.v E ↔ ¬WeakThree B r := by
  obtain ⟨E,h⟩ := sep (M.power M.omega) (weakD (RV.const B) (RV.view (V.root M))).neg
  refine ⟨E,fun z t => ((h z).mp t).1,fun r => ?_⟩
  rw [h,view_eq,and_iff_right ((M.power_spec _ _).mpr r.sub)]

end CohenWords.Internal
