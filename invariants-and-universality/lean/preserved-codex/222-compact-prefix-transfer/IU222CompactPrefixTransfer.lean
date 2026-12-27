import IU222CompactPrefixArithmetic

/-! Closed-cell hits are absolute for a literal common internal word
language and common mark code. This file supplies no inner model and
does not assert that L[p] meets those hypotheses. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {I O : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9800000
set_option maxRecDepth 7000

structure WordNumberLink (I O : Model.{u}) (W : Real I) (W' : Real O) where
  forward : N I → N O
  back : N O → N I
  left_inv : ∀ x, back (forward x) = x
  right_inv : ∀ y, forward (back y) = y
  lt_iff : ∀ x y, forward x < forward y ↔ x < y
  add : ∀ x y, forward (plus x y) = plus (forward x) (forward y)
  len : ∀ x, forward (lo x) = lo (forward x)
  letter : ∀ w i, forward (bool (look w i)) = bool (look (forward w) (forward i))
  mark : ∀ j w, Mark W' (forward j) (forward w) ↔ Mark W j w

namespace WordNumberLink
variable {W : Real I} {W' : Real O} (h : WordNumberLink I O W W')

theorem injective {i j : N I} (e : h.forward i = h.forward j) : i = j :=
  (h.left_inv i).symm.trans ((congrArg h.back e).trans (h.left_inv j))

theorem le_iff (i j : N I) : h.forward i ≤ h.forward j ↔ i ≤ j :=
  ⟨fun e => e.elim (fun u => .inl (h.injective u)) (fun u => .inr ((h.lt_iff i j).mp u)),
    fun e => e.elim (fun u => .inl (congrArg h.forward u)) (fun u => .inr ((h.lt_iff i j).mpr u))⟩

theorem exists_iff {P : N I → Prop} {Q : N O → Prop}
    (e : ∀ i, Q (h.forward i) ↔ P i) : (∃ j, Q j) ↔ ∃ i, P i := by
  constructor
  · rintro ⟨j,r⟩
    exact ⟨h.back j,(e _).mp (by simpa only [h.right_inv] using r)⟩
  · rintro ⟨i,r⟩
    exact ⟨h.forward i,(e _).mpr r⟩

theorem all_iff {P : N I → Prop} {Q : N O → Prop}
    (e : ∀ i, Q (h.forward i) ↔ P i) : (∀ j, Q j) ↔ ∀ i, P i := by
  constructor
  · exact fun f i => (e i).mp (f (h.forward i))
  · intro f j
    rw [← h.right_inv j]
    exact (e _).mpr (f (h.back j))

theorem bitPrefix_iff (w v : N I) :
    BitPrefix (h.forward w) (h.forward v) ↔ BitPrefix w v := by
  apply h.all_iff
  intro i
  rw [← h.len w,← h.letter w i,← h.letter v i,h.lt_iff]
  exact imp_congr_right fun _ => ⟨fun e => h.injective e,congrArg h.forward⟩

theorem stage_iff (j n v : N I) :
    WordStage W' (h.forward j) (h.forward n) (h.forward v) ↔ WordStage W j n v := by
  apply h.exists_iff
  intro t
  rw [← h.len t,h.le_iff,h.mark,h.bitPrefix_iff]

theorem surviving_iff (j w n : N I) :
    SurvivingWord W' (h.forward j) (h.forward w) (h.forward n) ↔ SurvivingWord W j w n := by
  apply h.exists_iff
  intro v
  have len : lo (h.forward v) = plus (lo (h.forward w)) (h.forward n) ↔
      lo v = plus (lo w) n := by
    rw [← h.len v,← h.len w,← h.add]
    exact ⟨fun e => h.injective e,congrArg h.forward⟩
  rw [len,h.bitPrefix_iff,h.stage_iff]

theorem closedHit_iff (j w : N I) :
    ClosedHit W' (h.forward j) (h.forward w) ↔ ClosedHit W j w := by
  rw [closedHit_iff_survivingWords,closedHit_iff_survivingWords]
  exact h.all_iff (h.surviving_iff j w)

end WordNumberLink
end IU222FO.DigitPredictor
