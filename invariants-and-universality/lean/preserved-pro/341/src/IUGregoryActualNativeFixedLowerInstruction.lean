import IUGregoryActualLowerAtomRewriteInstruction
import IUGregoryActualRecursiveConnectiveBranches
import IUGregoryActualDirectPhysicalChildSets

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Exact semantic form of a local fixed-five run instruction.
All tags in this rule are the actual numeral addresses; no
relation-label convention is inferred from a bare physical addr. -/
def RawFixedLowerLocalStep {D : Type u} (R : D→D→Prop)
    (omega atom neg binder all x c g y w : D) : Prop :=
  ((∀ z,¬R z c) ∧
    ∃ oldFront oldLabel newFront newLabel data,
      ModelsSetPair R x atom oldFront ∧ ModelsSetPair R oldFront oldLabel data ∧
      ModelsSetPair R y atom newFront ∧ ModelsSetPair R newFront newLabel data ∧
      DeltaFormula.fixedLowerSymbolF.realize R ![omega,atom,oldLabel,newLabel]) ∨
  (∃ b, ModelsSetPair R x neg b ∧ (∀ z,R z c ↔ z=b) ∧
    RawRunValue R g b w ∧ ModelsSetPair R y neg w) ∨
  (∃ b, ModelsSetPair R x binder b ∧ (∀ z,R z c ↔ z=b) ∧
    RawRunValue R g b w ∧ ModelsSetPair R y binder w) ∨
  (ModelsSetPair R x all c ∧ RawRunImage R g w) ∧ ModelsSetPair R y all w

namespace DeltaFormula

/-- Actual six-slot bounded raw program. Its sole parameter is
omega; each fixed connective tag is read as a numeral inside the
same ambient structure. -/
def fixedLowerRewriteInstructionF : DeltaFormula 6 :=
  (bindActualNumeralF 0 0 (fun up atom =>
    fixedLowerAtomRewriteF (up 0) atom (up 1) (up 2) (up 4))).bOr
  ((bindActualNumeralF 1 0 (fun up neg =>
    unaryRewriteF neg (up 1) (up 2) (up 3) (up 4) (up 5))).bOr
  ((bindActualNumeralF 2 0 (fun up binder =>
    unaryRewriteF binder (up 1) (up 2) (up 3) (up 4) (up 5))).bOr
   (bindActualNumeralF 3 0 (fun up all =>
    conjunctionRewriteF all (up 1) (up 2) (up 3) (up 4) (up 5)))))

theorem realize_fixedLowerRewriteInstructionF
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (x c g y w : ℕ) :
    fixedLowerRewriteInstructionF.realize (rawMem E) ![omega,x,c,g,y,w] ↔
      RawFixedLowerLocalStep (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3) x c g y w := by
  simp only [fixedLowerRewriteInstructionF,realize_bOr]
  unfold RawFixedLowerLocalStep
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · exact (realize_bindActualNumeralF H ext 0 0
      (fun up atom=>fixedLowerAtomRewriteF (up 0) atom (up 1) (up 2) (up 4))
      ![omega,x,c,g,y,w] rfl).trans
        (realize_fixedLowerAtomRewriteF (rawMem E) _ _ _ _ _ _)
  · exact (realize_bindActualNumeralF H ext 1 0
      (fun up neg=>unaryRewriteF neg (up 1) (up 2) (up 3) (up 4) (up 5))
      ![omega,x,c,g,y,w] rfl).trans (realize_unaryRewriteF (rawMem E) _ _ _ _ _ _ _)
  · exact (realize_bindActualNumeralF H ext 2 0
      (fun up binder=>unaryRewriteF binder (up 1) (up 2) (up 3) (up 4) (up 5))
      ![omega,x,c,g,y,w] rfl).trans (realize_unaryRewriteF (rawMem E) _ _ _ _ _ _ _)
  · exact (realize_bindActualNumeralF H ext 3 0
      (fun up all=>conjunctionRewriteF all (up 1) (up 2) (up 3) (up 4) (up 5))
      ![omega,x,c,g,y,w] rfl).trans (realize_conjunctionRewriteF (rawMem E) _ _ _ _ _ _ _)

end DeltaFormula

/-- The local translated clause only consults proper physical child
keys, even if it is embedded in a much larger actual run chart. -/
theorem RawFixedLowerLocalStep.dependencies
    {D : Type u} {R : D→D→Prop} {omega atom neg binder all x c g y w : D}
    (h : RawFixedLowerLocalStep R omega atom neg binder all x c g y w) :
    ∀ z,R z c→DirectPhysicalChild R neg binder all z x := by
  intro z hz
  rcases h with ⟨empty,_⟩|⟨b,hx,hc,_,_⟩|⟨b,hx,hc,_,_⟩|⟨⟨hx,_⟩,_⟩
  · exact (empty z hz).elim
  · exact Or.inl (((hc z).mp hz).symm ▸ hx)
  · exact Or.inr (Or.inl (((hc z).mp hz).symm ▸ hx))
  · exact Or.inr (Or.inr ⟨c,hx,hz⟩)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_fixedLowerRewriteInstructionF
#print axioms InvariantsUniversality.GregoryFragment.RawFixedLowerLocalStep.dependencies
