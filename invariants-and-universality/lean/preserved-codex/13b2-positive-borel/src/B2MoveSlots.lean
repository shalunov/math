import SharpMarkedTypeTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def tabulateBefore {A : Type} (n : Nat) (w s : Nat → A) (i : Nat) :=
  if i < n then w i else s (i - n)

def shiftLast (n i : Nat) := if i < n then i+1 else if i = n then 0 else i

theorem slot_move {A : Type} (n : Nat) (w s : Nat → A) :
    push (w n) (tabulateBefore n w s) ∘ shiftLast n = tabulateBefore (n+1) w s := by
  funext i
  by_cases a : i < n
  · simp only [Function.comp_apply,shiftLast,ite_eq_left a,push,tabulateBefore,ite_eq_left (show i < n+1 by omega)]
  by_cases t : i = n
  · subst i
    simp [Function.comp_apply,shiftLast,push,tabulateBefore]
  have e : n < i := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  simp only [Function.comp_apply,shiftLast,ite_eq_right a,ite_eq_right t,push,tabulateBefore,
    ite_eq_right (show ¬ j < n by omega),ite_eq_right (show ¬ j+1 < n+1 by omega),Nat.succ_sub_succ_eq_sub]

theorem markedSlotCondition {A : Type} (n : Nat) (u : A) (w s : Nat → A) :
    push u (tabulateBefore n w s) ∘ push 0 (fun i => i+n+1) = push u s := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [Function.comp_apply,push,tabulateBefore]

def slotStep (n : Nat) (d φ : Formula) : Formula :=
  sharpFEx (sharpFAnd (sharpRename (push 0 (fun i => i+n+1)) d) (sharpRename (shiftLast n) φ))

theorem slot_truth (B : V.obj) (n : Nat) (d φ : Formula) (w s : Nat → V.obj) :
    sharpSat V B (tabulateBefore n w s) (slotStep n d φ) ↔
      ∃ u, sharpLiteralConstructible V B u ∧ sharpSat V B (push u s) d ∧
        sharpSat V B (push u (tabulateBefore n w s) ∘ shiftLast n) φ := by
  unfold slotStep
  rw [sharp_sat_exist]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  rw [sharp_sat_and]
  exact and_congr ((sharp_class_rename _ _ _ _ _).trans (by rw [markedSlotCondition]))
    (sharp_class_rename _ _ _ _ _)

end IU13B2.Dyadic.InternalTree.Loom
