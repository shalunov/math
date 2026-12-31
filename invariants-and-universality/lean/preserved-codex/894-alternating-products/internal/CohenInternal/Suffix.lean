import CohenInternal.Indices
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

def Usually (P : Real M → Prop) := ∃ B : Real M, Dense B ∧ ∀ g, AllOpen B g → P g
def Almost (P : Real M → Prop) := ∀ k, Thin (fun r => ¬P r) k

theorem Usually.mono (v : Usually P₁) (d : ∀ x, P₁ x → Q₁ x) : Usually Q₁ := by
  obtain ⟨B,b,k⟩ := v
  exact ⟨B,b,fun g t => d _ (k g t)⟩

theorem Almost.mono (v : Almost P₁) (d : ∀ x, P₁ x → Q₁ x) : Almost Q₁ :=
  fun k => (v k).sub fun x b t => b (d x t)

theorem Almost.countable (ad : AD M) (d : ChoiceDef M P) (v : ∀ i, Almost (P i)) :
    Almost (fun x => ∀ i, P i x) := by
  intro k
  have h : ChoiceDef M (fun i r => ¬P i r) := fun i r => (d i r).neg
  exact (thin_sum (k:=k) ad h (fun i => v i _)).sub fun _ u => not_forall.mp u

variable {Y : Γ → Real M → Prop}
theorem usuallyD (d : D C.up.up (fun z => Y z.1.1 (view M z.2))) :
    D C (fun z => Usually (Y z)) := by
  apply D.exR
  let b := RV.view (V.last C)
  apply D.and (denseD b)
  apply allR
  exact (allOpenD b.up (RV.view (V.last C.up))).imp d

theorem almostD (d : D C.up.up.up (fun z => Y z.1.1.1 (view M z.2))) :
    D C (fun z => Almost (Y z)) := by
  apply D.allN;apply D.exR
  let k := (Num.norm (V.last C)).up
  let u := RV.view (V.last C.up)
  apply D.and (boundD u k)
  apply allR
  exact d.neg.imp (openD u.up k.up (RV.view (V.last C.up.up)))

def OverCat (W : Real M) (n : N M) (L : M.obj → Real M → Prop) :=
  Full W n (fun T => Usually (L T))

def OverMix (W : Real M) (n : N M) (L : M.obj → Real M → Real M → Prop) :=
  OverCat W n (fun T g => Almost (L T g))

theorem OverCat.mono {U U' : M.obj → Real M → Prop} (h : OverCat W n U)
    (d : ∀ T g, U T g → U' T g) : OverCat W n U' :=
  Full.mono h fun T y => Usually.mono y (d T)

theorem OverMix.mono {U U' : M.obj → Real M → Real M → Prop} (h : OverMix W n U)
    (d : ∀ T g r, U T g r → U' T g r) : OverMix W n U' :=
  OverCat.mono h fun T g y => Almost.mono y (d T g)

def CatFamily (M : Model.{u}) (Y : N M → M.obj → Real M → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {I : Γ → N M} {F : Γ → M.obj} {X : Γ → Real M},
    Num C I → V C F → RV C X → D C (fun γ => Y (I γ) (F γ) (X γ))

def MixFamily (M : Model.{u}) (Y : N M → M.obj → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {I : Γ → N M} {F : Γ → M.obj} {X Z : Γ → Real M},
    Num C I → V C F → RV C X → RV C Z → D C (fun γ => Y (I γ) (F γ) (X γ) (Z γ))

theorem OverCat.countable {U : N M → M.obj → Real M → Prop} (ad : AD M) (d : CatFamily M U)
    (h : ∀ i, OverCat W n (U i)) : OverCat W n (fun T g => ∀ i, U i T g) := by
  have f : Family M (fun i T => Usually (U i T)) := by
    intro Γ C I F i t
    apply usuallyD
    exact d i.up.up t.up.up (RV.view (V.last C.up))
  apply (Full.countable ad f h).mono
  intro T w
  exact dense_inter ad (P:=fun i => U i T) (fun i g => d i (V.const _) g) w

theorem OverMix.countable {U : N M → M.obj → Real M → Real M → Prop} (ad : AD M)
    (d : MixFamily M U) (h : ∀ i, OverMix W n (U i)) :
    OverMix W n (fun T g r => ∀ i, U i T g r) := by
  have f : CatFamily M (fun i T g => Almost (U i T g)) := by
    intro Γ C I F X i t g
    apply almostD
    exact d i.up.up.up t.up.up.up g.up.up.up (RV.view (V.last C.up.up))
  apply (OverCat.countable ad f h).mono
  intro T G w
  exact Almost.countable ad (P:=fun i => U i T G) (fun i r => d i (V.const _) (RV.const _) r) w

end CohenWords.Internal
