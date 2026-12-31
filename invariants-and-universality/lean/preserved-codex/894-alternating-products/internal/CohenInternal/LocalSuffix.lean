import CohenInternal.Localize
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

def CatRegion (M : Model.{u}) (Y : M.obj → Real M → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {F : Γ → M.obj} {X : Γ → Real M},
    V C F → RV C X → D C (fun γ => Y (F γ) (X γ))

def MixRegion (M : Model.{u}) (Y : M.obj → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {F : Γ → M.obj} {X Z : Γ → Real M},
    V C F → RV C X → RV C Z → D C (fun γ => Y (F γ) (X γ) (Z γ))

theorem High.relabel (v : High W n e E)
    (h : ∀ i, i < n → look w i = look e i) : High W n w E := by
  obtain ⟨H,b,g,t⟩ := v
  exact ⟨H,b,fun i l T y => by rw [h _ l];exact g i l T y,t⟩

theorem cat_localize_from (ad : AD M) (y : Localizes W n) {Y : M.obj → Real M → Prop}
    (d : CatRegion M Y) (h : ¬OverCat W n (fun T g => ¬ Y T g)) :
    ∃ w, High W n w (fun T => Typical (look w n) (Y T)) := by
  have f : Family M (fun w T => Typical w (Y T)) := by
    intro Γ C I F i t
    apply typicalD i
    exact d t.up.up (RV.view (V.last _))
  have g : ¬Full W n (fun T => ∀ w, ¬ Typical w (Y T)) := by
    intro u
    apply h
    apply u.mono
    intro T c
    apply byContradiction
    intro v
    obtain ⟨w,l⟩ := category_local ad (P₁:=Y T) (fun r => d (V.const _) r) v
    exact c w l
  obtain ⟨w,v⟩ := not_full_some ad (Y:=fun w T => ¬ Typical w (Y T)) (fun i t => (f i t).neg) g
  obtain ⟨e,k⟩ := y.apply (f (Num.const _) (V.root M)) v
  obtain ⟨u,t,b⟩ := add_cylinder n e w
  refine ⟨u,?_⟩
  rw [t]
  exact k.relabel b

theorem cat_localize (ad : AD M) (den : Density M) {Y : M.obj → Real M → Prop}
    (d : CatRegion M Y) (h : ¬OverCat W n (fun T g => ¬ Y T g)) :
    ∃ w, High W n w (fun T => Typical (look w n) (Y T)) := by
  have y : Localizes W n := D.ind (r:=Localizes W) (localizesD W (Num.norm (V.root M)))
    (local_zero W) (fun _ => local_step ad den) n
  exact cat_localize_from ad y d h

theorem mix_localize (ad : AD M) (den : Density M) {Y : M.obj → Real M → Real M → Prop}
    (d : MixRegion M Y) (h : ¬OverMix W n (fun T g r => ¬ Y T g r)) :
    ∃ w, High W n w (fun T => Typical (look w n)
      (fun g => Relative99 (Y T g) (look w (S n)))) := by
  have f : CatFamily M (fun w T g => Relative99 (Y T g) w) := by
    intro Γ C I F X i t x
    apply relativeD i
    exact d t.up.up.up x.up.up.up (RV.view (V.last _))
  have g : ∃ w, ¬OverCat W n (fun T x => ¬Relative99 (Y T x) w) := by
    apply not_forall.mp
    intro u
    apply h
    apply (OverCat.countable (U:=fun w T g => ¬Relative99 (Y T g) w)
      ad (fun i t x => (f i t x).neg) u).mono
    intro T G c k
    have b : Thin (Y T G) k := by
      apply byContradiction
      intro v
      obtain ⟨w,y⟩ := den (P:=Y T G) (fun r => d (V.const T) (RV.const G) r) ⟨k,v⟩
      exact c w y
    exact b.sub (fun _ t => not_not.mp t)
  obtain ⟨w,v⟩ := g
  obtain ⟨e,k⟩ := cat_localize ad den (Y:=fun T g => Relative99 (Y T g) w)
    (fun t x => f (Num.const w) t x) v
  obtain ⟨u,t,b⟩ := add_cylinder (S n) e w
  refine ⟨u,?_⟩
  rw [t,b n (next n)]
  exact k.relabel fun i l => b _ (ltS.mpr (.inr l))

end CohenWords.Internal
