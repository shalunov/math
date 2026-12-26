import Pullback922
import Mathlib.Data.Nat.Nth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

def free (q : Q) (r c j : ℕ) := q r (column c j) = none

instance decFree (q : Q) (r c : ℕ) : DecidablePred (free q r c) :=
  fun j => inferInstanceAs (Decidable (q r (column c j) = none))

def slot (q : Q) (r k : ℕ) :=
  column (left k) (Nat.count (free q r (left k)) (right k))

noncomputable def loc (q : Q) (r k : ℕ) :=
  column (left k) (Nat.nth (free q r (left k)) (right k))

def fill (q : Q) (x : W) : W := fun r k => (q r k).getD (x r (slot q r k))

noncomputable def erase (q : Q) (x : W) : W := fun r k => x r (loc q r k)

def extend (q p : Q) : Q :=
  fun r k => if q r k = none then p r (slot q r k) else q r k

variable {q p : Q} {x y : W}

theorem free_inf (h : Condition q) (r c : ℕ) : (Set.ofPred (free q r c)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨j,l,e⟩ := h r c (m+1)
  exact ⟨j,e,l⟩

theorem loc_free (h : Condition q) (r k : ℕ) : q r (loc q r k) = none :=
  nth_mem_of_infinite (free_inf h _ _) _

theorem slot_loc (h : Condition q) (r k : ℕ) : slot q r (loc q r k) = k := by
  simp [slot,loc,left,right,column,count_nth_of_infinite (free_inf h _ _)]

theorem loc_slot {r k : ℕ} (e : q r k = none) : loc q r (slot q r k) = k := by
  have g : free q r (left k) (right k) := by simpa [free,column,left,right] using e
  simp only [slot,loc,left,right,column,unpair_pair]
  exact (congrArg (pair (left k)) (Nat.nth_count g)).trans (Nat.pair_unpair _)

theorem fill_mem (q : Q) (x : W) : fill q x ∈ Ext q := by
  intro r k
  unfold fill
  cases q r k <;> simp

theorem erase_fill (h : Condition q) (x : W) : erase q (fill q x) = x := by
  funext r k
  simp [erase,fill,loc_free h,slot_loc h]

theorem fill_erase (h : x ∈ Ext q) : fill q (erase q x) = x := by
  funext r k
  rcases h r k with e | e
  · simp [fill,erase,e,loc_slot e]
  simp [fill,e]

theorem cont_fill (q : Q) : Continuous (fill q) := by
  refine continuous_pi fun r => continuous_pi fun k => ?_
  exact (continuous_of_discreteTopology (f := fun b : Bool => (q r k).getD b)).comp
    ((continuous_apply (slot q r k)).comp (continuous_apply r))

noncomputable def homeo (h : Condition q) : W ≃ₜ Ext q where
  toFun x := ⟨fill q x,fill_mem _ _⟩
  invFun x := erase q x.val
  left_inv := erase_fill h
  right_inv x := Subtype.ext (fill_erase x.property)
  continuous_toFun := (cont_fill q).subtype_mk _
  continuous_invFun := continuous_pi fun r => continuous_pi fun k =>
    ((continuous_apply (loc q r k)).comp (show Continuous (fun x : W => x r) from
      continuous_apply r)).comp (show Continuous (fun x : Ext q => x.val) from continuous_subtype_val)

theorem fill_iff (h : Condition q) : F (fill q x) (fill q y) ↔ F x y := by
  rw [F_window,F_window]
  suffices ∀ r, {k | fill q x r k ≠ fill q y r k}.Finite ↔ {k | x r k ≠ y r k}.Finite by
    unfold TypicalConstantSelection.F
    simp only [Set.Infinite,this]
  intro r
  constructor
  · intro f
    apply (f.image (slot q r)).subset
    intro k hk
    refine ⟨loc q r k,?_,slot_loc h _ _⟩
    simpa only [Set.mem_ofPred_eq,fill,loc_free h,slot_loc h,Option.getD_none] using hk
  · intro f
    apply (f.image (loc q r)).subset
    intro k hk
    have e : q r k = none := by
      cases g : q r k with
      | none => rfl
      | some b => exact (hk (by simp [fill,g])).elim
    refine ⟨slot q r k,?_,loc_slot e⟩
    exact fun g => hk (by simp [fill,show x r (slot q r k) = y r (slot q r k) from g])

theorem extend_below (q p : Q) : Below (extend q p) q := by
  intro r
  refine ⟨0,fun k _ => ?_⟩
  by_cases e : q r k = none
  · exact .inl e
  exact .inr (by simp [extend,e])

theorem extend_condition (hq : Condition q) (hp : Condition p) : Condition (extend q p) := by
  intro r c m
  obtain ⟨i,hi,e⟩ := hp r c m
  have l : i ≤ Nat.nth (free q r c) i :=
    Nat.le_nth fun hf => (free_inf hq r c hf).elim
  refine ⟨_,hi.trans l,?_⟩
  have f : q r (column c (Nat.nth (free q r c) i)) = none :=
    nth_mem_of_infinite (free_inf hq _ _) i
  simp only [extend,f,ite_true]
  simpa [slot,column,left,right,count_nth_of_infinite (free_inf hq _ _)] using e

theorem extend_cube (hq : Condition q) : Ext (extend q p) = fill q '' Ext p := by
  ext w
  constructor
  · intro hw
    have he : w ∈ Ext q := by
      intro r k
      by_cases e : q r k = none
      · exact .inl e
      simpa only [extend,ite_eq_right e] using hw r k
    refine ⟨erase q w,fun r k => ?_,fill_erase he⟩
    simpa only [extend,loc_free hq,ite_true,slot_loc hq,erase] using hw r (loc q r k)
  rintro ⟨u,hu,rfl⟩ r k
  by_cases e : q r k = none
  · simpa only [extend,e,ite_true,fill,Option.getD_none] using hu r (slot q r k)
  cases g : q r k with
  | none => contradiction
  | some b => simp [extend,g,fill]

end IU922
