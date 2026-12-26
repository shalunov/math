import Checks922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (FieldInvariant LightfaceDelta11 fieldRead Projection)
open IU923.CategoryCode (zipped zipped_prim zipped_word)

def spool (e : ℕ) (x z : S) :=
  (List.range z.length).map fun j =>
    if left j = 0 then e else if left j = 1 then x.getD (right j) 0
    else z.getD (right j) 0

theorem spool_pr {α : Type} [Primcodable α] {e : α → ℕ} {x z : α → S}
    (he : Primrec e) (hx : Primrec x) (hz : Primrec z) :
    Primrec (fun a => spool (e a) (x a) (z a)) := by
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hz)) (Primrec₂.mk ?_)
  exact Primrec.ite (Primrec.eq.comp (pl.comp Primrec.snd) (Primrec.const 0))
    (he.comp Primrec.fst) (Primrec.ite
      (Primrec.eq.comp (pl.comp Primrec.snd) (Primrec.const 1))
      ((Primrec.list_getD 0).comp (hx.comp Primrec.fst) (pr.comp Primrec.snd))
      ((Primrec.list_getD 0).comp (hz.comp Primrec.fst) (pr.comp Primrec.snd)))

theorem spool_eq (e : ℕ) (x z : X) (m : ℕ) :
    spool e (pref x m) (pref z m) = pref (tape e x z) m := by
  rw [spool,len]
  apply List.map_congr_left
  intro j hj
  have h := (unpair_right_le j).trans_lt (List.mem_range.mp hj)
  simp only [left,right,get x h,get z h,tape,Effective.KW922Eval.join]
  cases j.unpair.1 with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem zipped_eq (p : W × X) (m : ℕ) : zipped (fieldRead p m) = pref (prod p.1 p.2) m := by
  change zipped (_,pref p.2 m) = _
  rw [pref_word,pref_word,zipped_word]
  congr 1
  funext i
  simp [TypicalConstantSelection.pref,TypicalConstantSelection.flat,prod,flat,i.isLt]

theorem field_light_of_valid {e : ℕ} (h : Valid e) : LightfaceDelta11 (field e) := by
  have pol (b : Bool) : Projection fieldRead {p | (p ∈ field e ↔ b = true)} := by
    refine ⟨_,(Primrec.eq.comp (root_pr.comp (spool_pr (Primrec.const (pair e b.toNat))
      (zipped_prim.comp Primrec.fst) Primrec.snd)) (Primrec.const true)).computablePred,fun p => ?_⟩
    have s (w : X) (n : ℕ) : TypicalConstantSelection.pref w n = pref w n := rfl
    simp only [zipped_eq,s,spool_eq]
    exact root_analytic h (prod p.1 p.2) b
  exact ⟨by simpa using pol true,by simpa [Set.compl_def] using pol false⟩

def fails (f : S → Bool) (e : ℕ) := ∃ z, ∀ n, f (pref (tape e id z) n) = true

theorem fails_an {f : S → Bool} (h : Primrec f) :
    an (fun x _ => fails f (x 0)) := by
  refine ⟨_,(Primrec.eq.comp (h.comp (spool_pr
    ((Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0))
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.snd.comp Primrec.snd))) (Primrec.const true)).computablePred,fun x _ =>
    exists_congr fun z => forall_congr' fun n => ?_⟩
  cases n with
  | zero => rfl
  | succ k =>
    have a : List.range (k+1) = pref id (k+1) := by simp [pref]
    simp only [len,get x (Nat.succ_pos k),a,spool_eq]

theorem co_of_an {R : Set ℕ} (h : an (fun x _ => x 0 ∉ R)) :
    ∃ t, coIndex R t := by
  obtain ⟨_,ht,e⟩ := h
  have h₁ : Primrec (fun a : ℕ × S => pref (probe a.1) a.2.length) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec₂.mk (Primrec.fst.comp Primrec.fst))
  refine ⟨_,pre ht (h₁.pair (h₁.pair Primrec.snd)),fun i => ?_⟩
  simp only [len]
  exact e (probe i) (probe i)

def invariantIndex : Set ℕ := {e | Valid e ∧ FieldInvariant TypicalConstantSelection.F (field e)}

theorem invariant_code : ∃ t, coIndex invariantIndex t := by
  apply co_of_an
  apply an_eqv (an_or (fails_an invalid_pr) (fails_an invCheck_pr))
  intro x _
  change (fails invalidCheck (x 0) ∨ fails invCheck.check (x 0)) ↔
    ¬(Valid (x 0) ∧ FieldInvariant TypicalConstantSelection.F (field (x 0)))
  have fail (f : S → Bool) :
      fails f (x 0) ↔ ¬∀ z, ∃ n, f (pref (tape (x 0) id z) n) = false := by
    simp only [fails,not_forall,not_exists,Bool.not_eq_false]
  rw [fail,fail]
  by_cases hv : Valid (x 0)
  · have i := inv_reject hv
    have v : ∀ z, ∃ m, invalidCheck (pref (tape (x 0) id z) m) = false :=
      (valid_lightface _).mp hv
    simp [i,hv,v]
  have f : ¬∀ z, ∃ m, invalidCheck (pref (tape (x 0) id z) m) = false :=
    fun g => hv ((valid_lightface _).mpr g)
  simp [f,hv]

theorem invariant_coverage (P : Set (W × X)) :
    (LightfaceDelta11 P ∧ FieldInvariant TypicalConstantSelection.F P) ↔
    ∃ e ∈ invariantIndex, field e = P := by
  constructor
  · rintro ⟨hp,hi⟩
    obtain ⟨e,h,g⟩ := array_index hp
    have eq : field e = P := Set.ext fun p => g p.1 p.2
    exact ⟨e,⟨h,eq.symm ▸ hi⟩,eq⟩
  rintro ⟨e,⟨h,hi⟩,rfl⟩
  exact ⟨field_light_of_valid h,hi⟩

end IU922
