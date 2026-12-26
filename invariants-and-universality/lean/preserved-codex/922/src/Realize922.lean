import Project922
import IU921FiniteChecks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open JP491EffectiveSeparation (Code Label Child cyl denote denote_union denote_compl denote_cylinder)
open TypicalConstantSelection (cp_ball pr_decodeD decodeD decodeD_encode)
open Encodable

def addr (a : ℕ) := (Denumerable.ofNat S a).reverse

theorem addr_child (a i : ℕ) : addr (child a i) = addr a ++ [i] := by
  simp [addr,word_child]

theorem addr_zero : addr 0 = [] := by
  change (Denumerable.ofNat S (encode ([] : S))).reverse = []
  rw [Denumerable.ofNat_encode]
  rfl

def lab (d : Label) : ℕ := Option.casesOn d 2 fun p => Option.casesOn p 1 fun u => encode u + 3

theorem lab_pr : Primrec lab :=
  Primrec.option_casesOn Primrec.id (Primrec.const 2)
    (Primrec₂.mk (Primrec.option_casesOn Primrec.snd (Primrec.const 1)
      (Primrec₂.mk (Primrec.nat_add.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 3)))))

theorem lab_ne (d : Label) : lab d ≠ 0 := by
  rcases d with _ | (_ | u) <;> simp [lab]

def live (c : Code) (s : S) :=
  ∀ j < s.length, Branch (lab (c (s.take j))) (s.getD j 0)

open Classical in
noncomputable def tree (c : Code) (a : ℕ) :=
  if live c (addr a) then lab (c (addr a)) else 0

theorem live_step (c : Code) (s : S) (i : ℕ) :
    live c (s ++ [i]) ↔ live c s ∧ Branch (lab (c s)) i := by
  unfold live
  rw [List.length_append,List.length_singleton,Nat.forall_lt_succ_right]
  apply and_congr
  · refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [List.take_append_of_le_length hj.le,List.getD_eq_getElem?_getD,
      List.getElem?_append_left hj,List.getD_eq_getElem?_getD]
  rw [List.take_append_of_le_length le_rfl,List.take_length,List.getD_eq_getElem?_getD,
    List.getElem?_append_right le_rfl]
  simp

theorem live_nil (c : Code) : live c [] := by simp [live]

theorem tree_shape (c : Code) : Shape (tree c) := by
  classical
  have e (a : ℕ) : tree c a ≠ 0 ↔ live c (addr a) := by
    simp [tree,lab_ne]
  refine ⟨(e _).mpr (by rw [addr_zero]; exact live_nil c), fun a i => ?_⟩
  rw [e,addr_child,live_step]
  by_cases h : live c (addr a) <;> simp [tree,h,Branch]

theorem tree_wf {c : Code} (h : WellFounded (Child c)) : NoPath (tree c) := by
  apply (wf_iff (tree_shape c)).mp
  refine Subrelation.wf ?_ (InvImage.wf addr h)
  rintro _ a ⟨i,rfl,hi⟩
  refine ⟨i,addr_child a i,?_⟩
  by_cases g : live c (addr a)
  · rcases e : c (addr a) with _ | (_ | u)
    · exact .inl rfl
    · exact .inr ⟨rfl,by simpa [tree,g,e,Branch,lab] using hi⟩
    · simp [tree,g,e,Branch,lab] at hi
  simp [tree,g,Branch] at hi

theorem precomp {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop}
    {f : α → β} (h : ComputablePred p) (g : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨d,h⟩ := h
  exact ⟨fun a => d (f a),h.comp g⟩

theorem tree_comp {c : Code} (h : Computable c) : Computable (tree c) := by
  classical
  have hb : ComputablePred (fun z : ℕ × ℕ => Branch z.1 z.2) :=
    ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).and
      (Primrec.eq.comp Primrec.snd (Primrec.const 0)) |>.or
      (Primrec.eq.comp Primrec.fst (Primrec.const 2))).computablePred
  have hl : ComputablePred (live c) := by
    apply cp_ball Primrec.list_length
    exact precomp hb ((lab_pr.to_comp.comp (h.comp
      (Primrec.list_take.comp Primrec.snd Primrec.fst).to_comp)).pair
        ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd).to_comp)
  have ha : Primrec addr := Primrec.list_reverse.comp (Primrec.ofNat S)
  exact ComputablePred.ite (lab_pr.to_comp.comp (h.comp ha.to_comp))
    (Computable.const 0) (pre hl ha)

def digits (y : Y) (i : ℕ) := y (left i) == right i

def skip (a b : ℕ) := if b < a then b else b+1

def queryBit (d j : ℕ) :=
  let u : List Bool := decodeD (left d)
  let i := right d
  pair (left i) (if i < u.length then
    if u.getD i false then right i else skip (right i) j else j)

theorem queryBit_pr : Primrec₂ queryBit := by
  have u : Primrec (fun a : ℕ × ℕ => decodeD (α := List Bool) (left a.1)) :=
    pr_decodeD.comp (pl.comp Primrec.fst)
  have i := pr.comp (Primrec.fst (β := ℕ))
  have k := pr.comp i
  exact (Primrec₂.natPair.comp (pl.comp i) (Primrec.ite
    (Primrec.nat_lt.comp i (Primrec.list_length.comp u))
    (Primrec.ite (Primrec.eq.comp ((Primrec.list_getD false).comp u i) (Primrec.const true))
      k (Primrec.ite (Primrec.nat_lt.comp Primrec.snd k)
        Primrec.snd (Primrec.succ.comp Primrec.snd))) Primrec.snd)).to₂

theorem exists_skip (x a : ℕ) : (∃ b, x = skip a b) ↔ x ≠ a := by
  constructor
  · rintro ⟨b,rfl⟩
    unfold skip
    split <;> omega
  intro h
  by_cases l : x < a
  · exact ⟨x,by simp [skip,l]⟩
  exact ⟨x-1,by unfold skip; split <;> omega⟩

def readsCyl (y : Y) := action false keep
  (action true pair (action false keep (action true queryBit (atom y))))

theorem reads_iff (y : Y) (u : List Bool) :
    readsCyl y (encode u) ↔ digits y ∈ cyl u := by
  simp only [readsCyl,action,keep,ite_true,Bool.false_eq_true,ite_false]
  rw [not_exists]
  simp only [not_not,queryBit,left,right,unpair_pair,decodeD_encode,atom,cyl,
    PiNat.mem_cylinder_iff,digits,← List.getD_eq_getElem?_getD]
  apply forall_congr'
  intro i
  by_cases hi : i < u.length
  · cases g : u.getD i false <;> simp [hi,exists_skip]
  simp [hi]

theorem tree_value {c : Code} (h : WellFounded (Child c)) {v : Bits} {y : Y}
    (hr : Reads (tree c) v (readsCyl y)) :
    v 0 = true ↔ digits y ∈ denote c h [] := by
  suffices ∀ s, ∀ a, addr a = s → live c s →
      (v a = true ↔ digits y ∈ denote c h s) from this [] 0 addr_zero (live_nil _)
  intro s
  induction s using h.induction with
  | h s ih =>
    intro a ha hs
    have val : tree c a = lab (c s) := by simp [tree,ha,hs]
    have step (i : ℕ) (hi : c s = none ∨ c s = some none ∧ i = 0) :
        v (child a i) = true ↔ digits y ∈ denote c h (s ++ [i]) := by
      apply ih _ ⟨i,rfl,hi⟩ _ (by rw [addr_child,ha])
      apply (live_step _ _ _).mpr
      refine ⟨hs,?_⟩
      rcases hi with e | ⟨e,rfl⟩ <;> simp [e,lab,Branch]
    rcases e : c s with _ | (_ | u)
    · rw [hr.sup _ (by rw [val,e]; rfl),denote_union _ _ _ e,Set.mem_iUnion]
      exact exists_congr fun i => step _ (.inl e)
    · rw [hr.neg _ (by rw [val,e]; rfl),denote_compl _ _ _ e]
      exact not_congr (step 0 (.inr ⟨e,rfl⟩))
    rw [hr.leaf _ (encode u) (by rw [val,e]; rfl),denote_cylinder _ _ _ _ e]
    exact reads_iff _ _

theorem realize {c : Code} (hc : Computable c) (hw : WellFounded (Child c)) :
    ∃ n, Valid n ∧ ∀ y, Holds n y ↔ digits y ∈ denote c hw [] := by
  obtain ⟨n,hn⟩ := (label_indices _).mpr (tree_comp hc)
  have a : TreeAt n (tree c) := ⟨hn,tree_shape _,tree_wf hw⟩
  have b := a.next false keep keep_pr
  have d := b.next true pair Primrec₂.natPair
  have e := d.next false keep keep_pr
  have f := e.next true queryBit queryBit_pr
  have hm : Valid _ := ⟨_,f⟩
  refine ⟨_,hm,fun y => ?_⟩
  obtain ⟨v,hv⟩ := (hm.unique y).exists
  rw [root_iff hm hv]
  obtain ⟨l,hl,_,coh⟩ := hv
  rw [hl.unique f.1] at coh
  exact tree_value hw (retreat a.2.1 (retreat b.2.1
    (retreat d.2.1 (retreat e.2.1 (reads_of coh)))))

end IU922
