import IUGregoryActualUpperLiteralFiniteAtoms
import IUGregoryActualUpperLiteralReadComposites
import IUGregoryActualDirectFalseTapeKeyBanks

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawUpperAndExists {D : Type u} (R : D→D→Prop)
    (binder all root previous leaf : D) : Prop :=
  ∃ inner children,ModelsSetPair R root binder inner ∧
    ModelsSetPair R inner all children ∧ (∀ c,R c children ↔ c=previous ∨ c=leaf)

namespace DeltaFormula

def rawUpperAndExistsF {n : ℕ} (binder all root previous leaf : Fin n) : DeltaFormula n :=
  bindActualPair root (fun a tag inner=>
    (DeltaFormula.equal tag (a binder)).and
      (bindActualPair inner (fun b allTag children=>
        (DeltaFormula.equal allTag ((b ∘ a) all)).and
          (twoSet children ((b ∘ a) previous) ((b ∘ a) leaf)))))

theorem realize_rawUpperAndExistsF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (binder all root previous leaf : Fin n) (t : Fin n→D) :
    (rawUpperAndExistsF binder all root previous leaf).realize R t ↔
      RawUpperAndExists R (t binder) (t all) (t root) (t previous) (t leaf) := by
  unfold rawUpperAndExistsF RawUpperAndExists
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag inner=>
    tag=t binder ∧ ∃ children,ModelsSetPair R inner (t all) children ∧
      (∀ c,R c children ↔ c=t previous ∨ c=t leaf)) ?_).trans ?_
  · intro ss tag rr inner
    simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
    refine and_congr_right' ((realize_bindActualPair_of_exactRead R _ _ _ (fun label children=>
      label=t all ∧ (∀ c,R c children ↔ c=t previous ∨ c=t leaf)) ?_).trans ?_)
    · intro ss' label rr' children
      simp only [DeltaFormula.realize,realize_twoSet,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
    · simp only [Fin.snoc_last]
      constructor
      · rintro ⟨label,children,hP,rfl,hCh⟩
        exact ⟨children,hP,hCh⟩
      · rintro ⟨children,hP,hCh⟩
        exact ⟨t all,children,hP,rfl,hCh⟩
  · constructor
    · rintro ⟨tag,inner,hP,rfl,children,hCh,exactCh⟩
      exact ⟨inner,children,hP,hCh,exactCh⟩
    · rintro ⟨inner,children,hP,hCh,exactCh⟩
      exact ⟨t binder,inner,hP,rfl,children,hCh,exactCh⟩

end DeltaFormula

theorem actual_upper_and_exists {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    (binder all previous leaf : D) : ∃ root,RawUpperAndExists R binder all root previous leaf := by
  obtain ⟨children,hCh⟩ := pair previous leaf
  obtain ⟨s,r,_,hChildren,_⟩ := hCh
  obtain ⟨inner,hP⟩ := pair all r
  obtain ⟨root,hR⟩ := pair binder inner
  exact ⟨root,inner,r,hR,hP,hChildren⟩

noncomputable def ActualMarkedFormulaRead.actualUpperAndExistsAt
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n root : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    {p q : Formula (n+1)} (A : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (C : ActualMarkedFormulaRead.{u} (E:=E) nums B q)
    (h : RawUpperAndExists (rawMem E) (nums 2) (nums 3) root A.root C.root) :
    ActualMarkedFormulaRead.{u} (E:=E) nums B (p.gAnd q).existsOne := by
  -- Prop evidence is eliminated only into the three proof fields.
  have data : ∃ inner children,
      ModelsSetPair (rawMem E) root (nums 2) inner ∧ ModelsSetPair (rawMem E) inner (nums 3) children ∧
      ∀ c,rawMem E c children ↔ c=A.root ∨ c=C.root := h
  have hh := Classical.choose_spec (Classical.choose_spec data)
  exact ActualMarkedFormulaRead.actualExistsAt H parser tags hn hb hnb
    (ActualMarkedFormulaRead.actualAndAt H parser tags hn hb hnb A C hh.2.1 hh.2.2) hh.1

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawUpperAndExistsF
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actualUpperAndExistsAt
