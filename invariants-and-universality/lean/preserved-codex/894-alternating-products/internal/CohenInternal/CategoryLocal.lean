import CohenInternal.FirstPlayer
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

variable {s₀ : Fn M}

theorem first_fits (h : Inside s₀) (c : InCyl A (put 0 (s₀ (cp 0 0))))
    (v : ∀ j, guard (onI s₀) j A) (n : N M) :
    InCyl A (waiting s₀ n (playState s₀ A n)) := by
  apply D.ind (r:=fun i => InCyl A (waiting s₀ i (playState s₀ A i))) _ _ _ n
  · let i := Num.norm (V.root M)
    exact inCylD (RV.const A) (waitingD h i (playStateD h A i))
  · simpa only [waiting,turnI,play0 h,hi_cp,lo_cp] using c
  intro i b
  let j := promptI s₀ i (playState s₀ A i)
  have t : InCyl A (hi j) := by simpa only [j,promptI,hi_cp] using b
  have y := (fit_min (insideI h) (v j) t).1
  simp only [IU821FO.trial,j,promptI,onI,lo_cp,hi_cp] at y
  rw [waiting,turnI,playS h,hi_cp,lo_cp]
  simpa only [firstMove,replyMove,replyI,lo_cp,turnI,waiting,promptI] using y

theorem first_reads (h : Inside s₀) (c : InCyl A (put 0 (s₀ (cp 0 0))))
    (v : ∀ j, guard (onI s₀) j A) : input (firstMove s₀ A) (replyMove s₀ A) = A := by
  let p := first_inside h A
  let q := reply_inside h A
  have y (n) := word_calc (c:=fun i => hi (playState s₀ A i)) p q
    (graph_exists (playStateD h A (Num.norm (V.root _))).hi)
    (by rw [play0 h,hi_cp]) (fun j => by rw [playS h,hi_cp]) n
  apply Real.by_bit
  intro i
  have l := tll (next i) ((words p q).size (S i))
  rw [read_bit p q l,y]
  rw [y] at l
  exact ((first_fits h c v (S i)).down (prePut _ _) i l).symm

/-- The Banach–Mazur localization step for arbitrary model-definable
sections. Player II is interpreted by the book's greedy readout. -/
theorem category_local (ad : AD M) (d : Region M P₁) (h : ¬ Usually (fun x => ¬P₁ x)) :
    ∃ w, Typical w P₁ := by
  have e : PayDef M (fun p q => P₁ (input p q)) :=
    fun u v => d ((FnV.rd u).stream (FnV.rd v)).tape
  rcases determine (P:=fun p q => P₁ (input p q)) ad e with ⟨s,a,b⟩|⟨s,a,b⟩
  · obtain ⟨B,t,k⟩ := (both_banks a).1
    refine ⟨put 0 (s (cp 0 0)),B,t,fun r y w => ?_⟩
    have z := b _ _ (first_inside a r) (reply_inside a r) (following a r)
    rwa [first_reads a w (k r y)] at z
  obtain ⟨B,t,k⟩ := (both_banks a).2
  apply False.elim
  apply h
  refine ⟨B,t,fun r y => ?_⟩
  have z := b _ _ (left_in a r) (right_in a r) (follows_II a r)
  rwa [reads_input a (k r y)] at z

end CohenWords.Internal
