import IUPrintedErasureExpansionExistenceStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
variable {b : Ordinal.{u}}
variable {H : Set (RawPlacementPresentation b)} {S : Set (Rank b)}

def HasSameRosterBelow (x y : RawPlacementPresentation b) (r : Rank b) : Prop :=
  ∀ q : Before r,PlacementRosterLe (repeatedRaw x) (repeatedRaw y) q.1 ∧
        PlacementRosterLe (repeatedRaw y) (repeatedRaw x) q.1

theorem HasSameRosterBelow.down {x y : RawPlacementPresentation b} {r q : Rank b}
    (h : HasSameRosterBelow x y r) (hq : q.1≤r.1) : HasSameRosterBelow x y q :=
  fun t=>h ⟨t.1,t.2.trans_le hq⟩

theorem ExpansionTask.source_slots_below {q r : Rank b} (C : SlotRequirements q) (hq : q.1<r.1) :
    (ExpansionTask.many (sourceSlots C)).below r :=
  fun p hp=>(sourceSlots_below C p hp).trans hq

theorem expansion_transfer [Countable (Rank b)] (D : ErasureReaders H S)
    {x y : RawPlacementPresentation b} (r : Rank b) (hPre : HasSameRosterBelow x y r)
    (T : ErasureTree (Rank b)) :
    ∀ a d : ExpansionTask b, a.below r→ expansionTaskMatch x y a d→expansionValid D x T a→
    ∃ U,expansionValid D y U d ∧ T.shape=U.shape ∧
      List.Forall₂ (expansionSlotMatch x y) T.leaves U.leaves := by
  induction T with
  | keep q i =>
    intro a d ha hm hT
    cases a with
    | many l => exact False.elim hT
    | one p =>
      obtain ⟨rfl,hq⟩ := hT
      cases d with
      | many l => exact False.elim hm
      | one z =>
        obtain ⟨t,j⟩ := z
        have he : q=t := hm.1
        subst t
        exact ⟨.keep q j,⟨rfl,hq⟩,rfl,List.Forall₂.cons hm List.Forall₂.nil⟩
  | erased q n ts T ih =>
    intro a d ha hm hT
    cases a with
    | many l => exact False.elim hT
    | one p =>
      obtain ⟨s,i⟩ := p
      obtain ⟨he,hq,C,hTag,hName,hChild⟩ := hT
      change s=q at he
      subst s
      cases d with
      | many l => exact False.elim hm
      | one z =>
        obtain ⟨t,j⟩ := z
        have he : q=t := hm.1
        subst t
        have hQR : q.1<r.1 := ha
        obtain ⟨C',hName',hSlots⟩ := repeated_name_transport (hPre.down hQR.le)
          (D q hq) i j n C hm.2 hName
        obtain ⟨hTag',hSource⟩ := slotRequestMatch_source_target hSlots
        obtain ⟨U,hChild',hShape,hLeaf⟩ := ih (.many (sourceSlots C)) (.many (sourceSlots C'))
          (ExpansionTask.source_slots_below C hQR) hSource hChild
        refine ⟨.erased q n ts U,⟨rfl,hq,C',hTag'.symm.trans hTag,hName',hChild'⟩,?_,hLeaf⟩
        simpa only [ErasureTree.shape] using congrArg (ErasureTree.erased q n ts) hShape
  | nil =>
    intro a d ha hm hT
    cases a with
    | one p => exact False.elim hT
    | many l =>
      change l=[] at hT
      subst l
      cases d with
      | one p => exact False.elim hm
      | many m =>
        have he : m=[] := List.forall₂_nil_left_iff.mp hm
        subst m
        exact ⟨.nil,rfl,rfl,List.Forall₂.nil⟩
  | cons T U ihT ihU =>
    intro a d ha hm h
    cases a with
    | one p => exact False.elim h
    | many l =>
      cases l with
      | nil => exact False.elim h
      | cons p l =>
        cases d with
        | one z => exact False.elim hm
        | many m =>
          obtain ⟨z,m,hp,hl,rfl⟩ := List.forall₂_cons_left_iff.mp hm
          obtain ⟨V,hV,eqV,hL⟩ := ihT (.one p) (.one z) (ha p (List.mem_cons_self)) hp h.1
          obtain ⟨W,hW,eqW,hR⟩ := ihU (.many l) (.many m)
            (fun t ht=>ha t (List.mem_cons_of_mem _ ht)) hl h.2
          exact ⟨.cons V W,⟨hV,hW⟩,congrArg₂ ErasureTree.cons eqV eqW,List.rel_append hL hR⟩

theorem expansion_detect [Countable (Rank b)] (D : ErasureReaders H S)
    {x y : RawPlacementPresentation b} (r : Rank b) (hPre : HasSameRosterBelow x y r)
    (T : ErasureTree (Rank b)) :
    ∀ (U : ErasureTree (Rank b)) (a d : ExpansionTask b), a.below r→expansionValid D x T a→
      expansionValid D y U d→ T.shape=U.shape→
      List.Forall₂ (expansionSlotMatch x y) T.leaves U.leaves →
      expansionTaskMatch x y a d := by
  induction T with
  | keep q i =>
    intro U a d ha hT hU hShape hLeaf
    cases a with
    | many l => exact False.elim hT
    | one p =>
      obtain ⟨rfl,hS⟩ := hT
      cases U <;> simp [ErasureTree.shape] at hShape
      case keep t j =>
        have e : q=t := hShape
        subst t
        cases d with
        | many m => exact False.elim hU
        | one z =>
          obtain ⟨rfl,h⟩ := hU
          exact (List.forall₂_cons.mp hLeaf).1
  | erased q n ts T ih =>
    intro U a d ha hT hU hShape hLeaf
    cases a with
    | many l => exact False.elim hT
    | one p =>
      obtain ⟨s,i⟩ := p
      obtain ⟨he,hq,C,hTag,hName,hChild⟩ := hT
      change s=q at he
      subst s
      cases U <;> simp [ErasureTree.shape] at hShape
      case erased t m us U =>
        obtain ⟨rfl,rfl,rfl,hSh⟩ := hShape
        cases d with
        | many l => exact False.elim hU
        | one z =>
          obtain ⟨u,j⟩ := z
          obtain ⟨he,hq',C',hTag',hName',hChild'⟩ := hU
          change u=q at he
          subst u
          have hQR : q.1<r.1 := ha
          have hSlots := ih U (.many (sourceSlots C)) (.many (sourceSlots C'))
            (ExpansionTask.source_slots_below C hQR) hChild hChild' hSh hLeaf
          have hReq := source_target_slotRequestMatch (hTag.trans hTag'.symm) hSlots
          exact ⟨rfl,repeated_names_separate (hPre.down hQR.le) (D q hq) i j n hName hName' hReq⟩
  | nil =>
    intro U a d ha hT hU hShape hLeaf
    cases a with
    | one p => exact False.elim hT
    | many l =>
      change l=[] at hT
      subst l
      cases U <;> simp [ErasureTree.shape] at hShape
      case nil =>
        cases d with
        | one z => exact False.elim hU
        | many m =>
          change m=[] at hU
          subst m
          exact List.Forall₂.nil
  | cons T W ihT ihW =>
    intro U a d ha hT hU hShape hLeaf
    cases a with
    | one p => exact False.elim hT
    | many l =>
      cases l with
      | nil => exact False.elim hT
      | cons p l =>
        cases U <;> simp [ErasureTree.shape] at hShape
        case cons V X =>
          have he := hShape
          have hl := append_forall₂_split (shape_eq_leafCount he.1) hLeaf
          cases d with
          | one z => exact False.elim hU
          | many m =>
            cases m with
            | nil => exact False.elim hU
            | cons z m =>
              have hA := ihT V (.one p) (.one z) (ha p (List.mem_cons_self)) hT.1 hU.1 he.1 hl.1
              have hB := ihW X (.many l) (.many m)
                (fun t ht=>ha t (List.mem_cons_of_mem _ ht)) hT.2 hU.2 he.2 hl.2
              exact List.Forall₂.cons hA hB

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.expansion_transfer
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.expansion_detect
