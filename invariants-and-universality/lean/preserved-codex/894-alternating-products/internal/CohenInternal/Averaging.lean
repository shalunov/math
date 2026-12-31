import CohenInternal.LotteryStep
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

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

def accuracy (i : N M) := plus (times i (three M)) 1

theorem accuracyD (i : Num C I) : Num C (fun t => accuracy (I t)) :=
  (timesD i (Num.const _)).add (Num.const _)

theorem accuracy_zero (M : Model.{u}) : accuracy (0:N M) = 1 := by
  rw [accuracy,times0,zp]

theorem accuracy_step (i : N M) : accuracy (S i) = plus (three M) (accuracy i) := by
  rw [accuracy,timesS,comm _ (three M),add_assoc]
  rfl

/-- Ordered finite-lottery averaging, with an internal dyadic error
budget 2^-(1+3n) at the last section and 1/2 at the root. -/
theorem average_later (ad : AD M) (h : High W n u E) (s : N M) (A : Real M)
    (g : ∀ i, i < n → Gate W i (look s i) (look s (S i)))
    (f : ∀ T, E T → Later L₀ j u (look s n) (accuracy n) (bank A T n n)) :
    Later L₀ j u (look s 0) 1 A := by
  obtain ⟨H,a,y,d⟩ := h
  let G := fun i => ∀ T, M.mem T (cut H i) →
    Later L₀ j u (look s i) (accuracy i) (bank A T n i)
  have w {Γ : Type u} {C : Ctx M Γ} {I : Γ → N M} (i : Num C I) :
      D C (fun z => G (I z)) := by
    apply D.all
    let x := V.last C
    exact (x.mem (cutD (V.const _) i.up)).imp (laterD _ _ _ ((Num.const _).look i.up)
      (accuracyD i.up) (banksD A n x i.up))
  have b (k) : k ≤ n → G k → G 0 := by
    apply D.ind (r:=fun i => i ≤ n → G i → G 0) _ _ _ k
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp ((w i).imp (w (Num.const _)))
    · exact fun _ p => p
    intro i ih t v
    have l := Sle.mp t
    apply ih (.inr l)
    intro T r
    apply gate_later ad (g i l) _ (y i l T r)
    · intro R c
      have q := v _ c
      rw [accuracy_step,bank_next _ _ l,bank_push _ _ _ (refl _) (.inr l),
        push_spec,ite_eq_left rfl] at q
      exact q
    exact fun x => (pushD (V.const _) (Num.const _) x).mem (V.const _)
  have z := b n (refl _) (fun T r => f T (d T r)) _ a
  rw [accuracy_zero,bank_zero] at z
  exact z

theorem Later.win (f : Later L₀ j u c₀ 1 B) :
    ∃ t, OpenCode c₀ (cp (cp j t) u) B := by
  obtain ⟨k,y⟩ := f
  obtain ⟨i,_,v⟩ := (y k (refl _)).some (L₀.nonempty _) (loses_pred _ _ _ _ _ _)
  exact ⟨_,not_not.mp v⟩

end CohenWords.Internal
