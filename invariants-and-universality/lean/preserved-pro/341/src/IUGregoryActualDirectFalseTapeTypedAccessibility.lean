import IUGregoryActualDirectFalseTapeLocalComplete
import IUGregoryActualDirectParserPhysicalSchema

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem RawBank.typed_child_parser_edge {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {B : RawBank} {omega base d p a : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d p)
    (child : DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3) a p) :
    ∃ depth,TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base depth a ∧
      B.Depends (base+depth,a+4) (base+d,p+4) := by
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  cases typed with
  | atomNode stamp =>
    obtain ⟨_,⟨fr,_,hp,_,_⟩,_⟩ := stamp
    rw [DirectPhysicalChild.at_pair hp] at child
    simp [ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide)] at child
  | @negNode d p body hp typed =>
    have eq : a=body := by
      rw [DirectPhysicalChild.at_pair hp] at child
      simpa [ne 1 3 (by decide)] using child
    subst a
    have head := (parser.2 (base+d) p).2.1 body hp
    exact ⟨d,typed,by simp only [RawBank.Depends,head]⟩
  | @binderNode d p body hp typed =>
    have eq : a=body := by
      rw [DirectPhysicalChild.at_pair hp] at child
      simpa [ne 2 3 (by decide)] using child
    subst a
    have head := (parser.2 (base+d) p).2.2.1 body hp
    exact ⟨d+1,typed,by simp only [Nat.add_assoc,RawBank.Depends,head]⟩
  | @allNode d p roster hp typed =>
    have ha : rawMem E a roster := by
      rw [DirectPhysicalChild.at_pair hp] at child
      simpa [ne 3 1 (by decide),ne 3 2 (by decide)] using child
    obtain ⟨head,childIndex⟩ := (parser.2 (base+d) p).2.2.2.1 roster hp
    refine ⟨d,typed a ha,?_⟩
    simp only [RawBank.Depends,head]
    exact ⟨a,by simp [childIndex a,ha]⟩

/-- The valid parser's actual address/depth graph gives all the
well-foundedness needed by these valuation runs. No global raw
set well-foundedness or extra WF premise about a Legal root. -/
theorem RawBank.typed_physical_formula_child_accessible {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {B : RawBank} {omega base d p : ℕ} (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (wf : WellFounded B.Depends)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d p) :
    Acc (DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3)) p := by
  have access (t : ℕ × ℕ) : ∀ depth root,t=(base+depth,root+4)→
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base depth root→
      Acc (DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3)) root := by
    induction t using wf.induction with
    | h t smaller =>
      rintro depth root rfl code
      refine Acc.intro root (fun a edge=>?_ )
      obtain ⟨depth',code',codeEdge⟩ := RawBank.typed_child_parser_edge H parser code edge
      exact smaller _ codeEdge depth' a rfl code'
  exact access (base+d,p+4) d p rfl typed

theorem valuation_key_accessible_of_formula_child {D : Type u} {R : D→D→Prop}
    (neg binder all : D) {root : D}
    (ac : Acc (DirectPhysicalChild R neg binder all) root) :
    ∀ key w v,RawValuationKey R key root w v→Acc (RawValuationKeyBelow R neg binder all) key := by
  induction ac with
  | intro node _ next =>
    intro key w v located
    refine Acc.intro key ?_
    rintro key' ⟨parent,pw,pv,child,cw,cv,hParent,hChild,edge⟩
    have latter := (located.components_unique hParent).1
    exact next child (latter.symm ▸ edge) key' cw cv hChild

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.typed_physical_formula_child_accessible
