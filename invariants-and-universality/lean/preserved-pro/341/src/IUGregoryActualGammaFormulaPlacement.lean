import IUGregoryTypedRawAtomTapeStock
import IUGregoryNativeOmegaStandardStock
import IUGregoryOriginalPhysicalLabels
import IUGregoryActualLiteralGammaPairAccessibility

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

/-- A raw occurrence of the **literal** source formula. In a
conjunction every actual member is named by the supplied chart and
every corresponding source child appears, with duplicates allowed.
Atoms retain the original reserved identity and positive labels. -/
inductive ActualGammaFormulaPlacement {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) (base : ℕ) :
    (d : ℕ) → Formula (base+d) → ℕ → Prop
  | equality {d x : ℕ} {i j : Fin (base+d)} :
      TypedRawAtomTape (E:=E) nums x (nums 0) (nums 0) ![i,j] →
      ActualGammaFormulaPlacement nums base d (.equal i j) x
  | relation {d x k l : ℕ} {t : Fin k→Fin (base+d)} :
      TypedRawAtomTape (E:=E) nums x (nums 0) (nums (l+1)) t →
      ActualGammaFormulaPlacement nums base d (.relation l t) x
  | negation {d x y : ℕ} {p : Formula (base+d)} :
      ModelsSetPair (rawMem E) x (nums 1) y →
      ActualGammaFormulaPlacement nums base d p y →
      ActualGammaFormulaPlacement nums base d (.neg p) x
  | existential {d x y : ℕ} {p : Formula (base+(d+1))} :
      ModelsSetPair (rawMem E) x (nums 2) y →
      ActualGammaFormulaPlacement nums base (d+1) p y →
      ActualGammaFormulaPlacement nums base d (.existsOne p) x
  | conjunction {d x c : ℕ} {p : ℕ→Formula (base+d)} (chart : ℕ→ℕ) :
      ModelsSetPair (rawMem E) x (nums 3) c →
      (∀ y,rawMem E y c↔∃ i,chart i=y) →
      (∀ i,ActualGammaFormulaPlacement nums base d (p i) (chart i)) →
      ActualGammaFormulaPlacement nums base d (.conjunction p) x

theorem ActualGammaFormulaPlacement.typed {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {base d x : ℕ} {p : Formula (base+d)}
    (place : ActualGammaFormulaPlacement (E:=E) nums base d p x) :
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d x := by
  induction place with
  | equality h => exact .atomNode h
  | relation h => exact .atomNode h
  | negation pair _ ih => exact .negNode pair ih
  | existential pair _ ih => exact .binderNode pair ih
  | conjunction chart pair members _ ih =>
    exact .allNode pair (fun a ha=>by
      obtain ⟨i,rfl⟩ := (members a).mp ha
      exact ih i)

private theorem literalGammaAtomFrame_accessible
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n k x tag sym : ℕ}
    {args : Fin k→Fin n} (H : OmegaStandard E nums omega)
    (h : TypedRawAtomTape (E:=E) nums x (nums tag) (nums sym) args) :
    Acc (rawMem E) x := by
  let R := rawMem E
  obtain ⟨g,⟨p,q,hX,hP,hQ⟩,index⟩ := h
  have wg : Acc R g := by
    refine .intro _ ?_
    intro u hu
    obtain ⟨i,h⟩ := index.2 u hu
    exact h.gammaLiteral_accessible_of_components (H.nat_accessible i.val)
      (H.nat_accessible (args i).val)
  have wq : Acc R q := hQ.gammaLiteral_accessible_of_components (H.nat_accessible k) wg
  have wp : Acc R p := hP.gammaLiteral_accessible_of_components (H.nat_accessible sym) wq
  exact hX.gammaLiteral_accessible_of_components (H.nat_accessible tag) wp

/-- Complete raw local frames aligned to the actual externally
well-founded source tree imply membership in the real WFPart.
No inference from N's own unverified claim of well-foundedness. -/
theorem ActualGammaFormulaPlacement.accessible {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {omega base d x : ℕ} {p : Formula (base+d)} (H : OmegaStandard E nums omega)
    (place : ActualGammaFormulaPlacement (E:=E) nums base d p x) :
    Acc (rawMem E) x := by
  induction place with
  | equality h => exact literalGammaAtomFrame_accessible H h
  | relation h => exact literalGammaAtomFrame_accessible H h
  | negation pair _ ih =>
    exact pair.gammaLiteral_accessible_of_components (H.nat_accessible 1) ih
  | existential pair _ ih =>
    exact pair.gammaLiteral_accessible_of_components (H.nat_accessible 2) ih
  | conjunction chart pair members _ ih =>
    refine pair.gammaLiteral_accessible_of_components (H.nat_accessible 3) (.intro _ ?_)
    intro a ha
    obtain ⟨i,rfl⟩ := (members a).mp ha
    exact ih i

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.ActualGammaFormulaPlacement.typed
#print axioms InvariantsUniversality.GregoryFragment.ActualGammaFormulaPlacement.accessible
