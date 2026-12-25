import IUGregoryActualAdmissibleNamedAssignmentSnoc
import IUGregoryActualAdmissibleNamedOccurrenceNegation

open Function
universe bindD

namespace InvariantsUniversality.GregoryFragment

def RawNamedBinderArgs {D : Type bindD} (R : D→D→Prop)
    (omega name args args' : D) : Prop :=
  ∃ width graph width' graph',ModelsSetPair R args width graph ∧
    ModelsSetPair R args' width' graph' ∧ R width omega ∧
    RawNamedAssignmentGraph R width omega graph ∧
    R name omega ∧ (∀ x,R x width'↔R x width∨x=width) ∧
    RawNamedGraphSnoc R width name graph graph'

def RawNamedBinderOccurrence {D : Type bindD} (R : D→D→Prop)
    (omega binder name parent child : D) : Prop :=
  ∃ root args body args',ModelsSetPair R parent root args ∧
    ModelsSetPair R child body args' ∧ ModelsSetPair R root binder body ∧
    RawNamedBinderArgs R omega name args args'

namespace DeltaFormula

def rawNamedBinderArgsInnerF {n : ℕ}
    (omega name width graph args' : Fin n) : DeltaFormula n :=
  bindActualPair args' fun up width' graph' =>
    (DeltaFormula.mem (up width) (up omega)).and
      ((rawNamedAssignmentGraphF (up width) (up omega) (up graph)).and
        (rawNamedBinderGraphF (up omega) (up width) width' (up name) (up graph) graph'))

theorem realize_rawNamedBinderArgsInnerF {D : Type bindD} (R : D→D→Prop)
    {n : ℕ} (omega name width graph args' : Fin n) (v : Fin n→D) :
    (rawNamedBinderArgsInnerF omega name width graph args').realize R v ↔
      ∃ width' graph',ModelsSetPair R (v args') width' graph' ∧ R (v width) (v omega) ∧
        RawNamedAssignmentGraph R (v width) (v omega) (v graph) ∧
        R (v name) (v omega) ∧ (∀ x,R x width'↔R x (v width)∨x=v width) ∧
        RawNamedGraphSnoc R (v width) (v name) (v graph) graph' := by
  unfold rawNamedBinderArgsInnerF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a width' b graph'
  simp only [DeltaFormula.realize,realize_rawNamedAssignmentGraphF,realize_rawNamedBinderGraphF,
    Fin.snoc_castSucc,Fin.snoc_last]

def rawNamedBinderArgsF {n : ℕ} (omega name args args' : Fin n) : DeltaFormula n :=
  bindActualPair args fun up width graph =>
    rawNamedBinderArgsInnerF (up omega) (up name) width graph (up args')

theorem realize_rawNamedBinderArgsF {D : Type bindD} (R : D→D→Prop)
    {n : ℕ} (omega name args args' : Fin n) (v : Fin n→D) :
    (rawNamedBinderArgsF omega name args args').realize R v ↔
      RawNamedBinderArgs R (v omega) (v name) (v args) (v args') := by
  unfold rawNamedBinderArgsF
  have read : (bindActualPair args (fun up width graph=>
      rawNamedBinderArgsInnerF (up omega) (up name) width graph (up args'))).realize R v ↔
      ∃ width graph,ModelsSetPair R (v args) width graph ∧
        ∃ width' graph',ModelsSetPair R (v args') width' graph' ∧ R width (v omega) ∧
          RawNamedAssignmentGraph R width (v omega) graph ∧
          R (v name) (v omega) ∧ (∀ x,R x width'↔R x width∨x=width) ∧
          RawNamedGraphSnoc R width (v name) graph graph' := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a width b graph
    simp only [realize_rawNamedBinderArgsInnerF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨w,g,hp,w',g',hp',hw,hg,hn,hs,hstep⟩
    exact ⟨w,g,w',g',hp,hp',hw,hg,hn,hs,hstep⟩
  · rintro ⟨w,g,w',g',hp,hp',hw,hg,hn,hs,hstep⟩
    exact ⟨w,g,hp,w',g',hp',hw,hg,hn,hs,hstep⟩

def rawNamedBinderOccurrenceInnerF {n : ℕ} (omega binder name root args child : Fin n) :
    DeltaFormula n :=
  bindActualPair child fun up body args' =>
    (actualPair (up root) (up binder) body).and
      (rawNamedBinderArgsF (up omega) (up name) (up args) args')

theorem realize_rawNamedBinderOccurrenceInnerF {D : Type bindD} (R : D→D→Prop)
    {n : ℕ} (omega binder name root args child : Fin n) (v : Fin n→D) :
    (rawNamedBinderOccurrenceInnerF omega binder name root args child).realize R v ↔
      ∃ body args',ModelsSetPair R (v child) body args' ∧
        ModelsSetPair R (v root) (v binder) body ∧
        RawNamedBinderArgs R (v omega) (v name) (v args) args' := by
  unfold rawNamedBinderOccurrenceInnerF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a body b args'
  simp only [DeltaFormula.realize,realize_actualPair,realize_rawNamedBinderArgsF,
    Fin.snoc_castSucc,Fin.snoc_last]

def rawNamedBinderOccurrenceF {n : ℕ} (omega binder name parent child : Fin n) : DeltaFormula n :=
  bindActualPair parent fun up root args =>
    rawNamedBinderOccurrenceInnerF (up omega) (up binder) (up name) root args (up child)

theorem realize_rawNamedBinderOccurrenceF {D : Type bindD} (R : D→D→Prop)
    {n : ℕ} (omega binder name parent child : Fin n) (v : Fin n→D) :
    (rawNamedBinderOccurrenceF omega binder name parent child).realize R v ↔
      RawNamedBinderOccurrence R (v omega) (v binder) (v name) (v parent) (v child) := by
  unfold rawNamedBinderOccurrenceF
  have looked : (bindActualPair parent (fun up root args =>
      rawNamedBinderOccurrenceInnerF (up omega) (up binder) (up name) root args (up child))).realize R v ↔
      ∃ p g,ModelsSetPair R (v parent) p g ∧
        ∃ q g',ModelsSetPair R (v child) q g' ∧ ModelsSetPair R p (v binder) q ∧
          RawNamedBinderArgs R (v omega) (v name) g g' := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a root b args
    simp only [realize_rawNamedBinderOccurrenceInnerF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [looked]
  constructor
  · rintro ⟨p,g,h,q,g',h',hb,hArgs⟩
    exact ⟨p,g,q,g',h,h',hb,hArgs⟩
  · rintro ⟨p,g,q,g',h,h',hb,hArgs⟩
    exact ⟨p,g,h,q,g',h',hb,hArgs⟩

end DeltaFormula

/-- Decode the actual stored old assignment and its last-slot extension.
Even if the accepted packet did not name an intended natural width
in advance, actual extensionality identifies its successor width. -/
theorem OmegaStandard.rawNamedBinderOccurrence_actual_read
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega parent child name : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a↔rawMem E x b)→a=b)
    (h : RawNamedBinderOccurrence (rawMem E) omega (nums 2) name parent child) :
    ∃ (n a root body args old args' new : ℕ) (t : Fin n→ℕ),name=nums a ∧
      ModelsSetPair (rawMem E) parent root args ∧ ModelsSetPair (rawMem E) args (nums n) old ∧
      ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) old ∧
      ModelsSetPair (rawMem E) root (nums 2) body ∧ ModelsSetPair (rawMem E) child body args' ∧
      ModelsSetPair (rawMem E) args' (nums (n+1)) new ∧
      RawNamedGraphSnoc (rawMem E) (nums n) (nums a) old new := by
  obtain ⟨p,g,q,g',hp,hq,hb,w,old,w',new,hg,hg',hw,hOld,hn,hSucc,hSnoc⟩ := h
  obtain ⟨n,rfl⟩ := (H.2.2 w).mp hw
  obtain ⟨a,rfl⟩ := (H.2.2 name).mp hn
  obtain ⟨t,ht⟩ := H.rawNamedAssignmentGraph_exact.mp hOld
  have eq : w'=nums (n+1) := ext _ _ fun z=>(hSucc z).trans (H.2.1 n z).symm
  exact ⟨n,a,p,q,g,old,g',new,t,rfl,hp,hg,ht,hb,hq,eq ▸ hg',hSnoc⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedBinderOccurrenceF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.rawNamedBinderOccurrence_actual_read
