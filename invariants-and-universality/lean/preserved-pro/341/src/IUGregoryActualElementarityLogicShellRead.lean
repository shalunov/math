import IUGregoryActualElementarityLogicShell
import IUGregoryActualFiniteUniversalTrace
import IUGregoryFiniteExpansionPairTheory
import Mathlib.Tactic.Tauto

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace ActualMarkedFormulaRead

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

def actualNegAt {n root : ℕ} {p : Formula n}
    (P : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (h : ModelsSetPair (rawMem E) root (nums 1) P.root) :
    ActualMarkedFormulaRead.{u} (E:=E) nums B p.neg where
  root := root
  typed := .negNode h P.typed
  marked := RawBank.mark_actual_unary_wrapper false parser h P.marked
  truth D I id t := (OriginalPhysicalTrue.neg_exact H parser tags hn hb hnb h P.typed I t).trans
    (not_congr (P.truth D I id t))

include H parser tags hn hb hnb in
theorem actualReadBinaryAnd {n root : ℕ} {p q : Formula n}
    (P : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (Q : ActualMarkedFormulaRead.{u} (E:=E) nums B q)
    (h : RawMarkedBinaryAnd (rawMem E) (nums 3) P.root Q.root root) :
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B (p.gAnd q),A.root=root := by
  obtain ⟨rows,hP,hRows⟩ := h
  exact ⟨actualAndAt H parser tags hn hb hnb P Q hP hRows,rfl⟩

include H parser tags hn hb hnb in
theorem actualReadImplication {n root : ℕ} {p q : Formula n}
    (P : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (Q : ActualMarkedFormulaRead.{u} (E:=E) nums B q)
    (h : RawMarkedImplication (rawMem E) (nums 1) (nums 3) P.root Q.root root) :
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B (p.gImp q),A.root=root := by
  obtain ⟨inner,denied,hRoot,hDenied,hInner⟩ := h
  let notQ := actualNegAt H parser tags hn hb hnb Q hDenied
  obtain ⟨X,hX⟩ := actualReadBinaryAnd H parser tags hn hb hnb P notQ hInner
  subst inner
  let Y := actualNegAt H parser tags hn hb hnb X hRoot
  refine ⟨⟨root,Y.typed,Y.marked,fun D I id t=> (Y.truth D I id t).trans ?_⟩,rfl⟩
  simp only [Formula.realize,Formula.realize_gAnd,Formula.realize_gImp]
  tauto

include H parser tags hn hb hnb in
theorem actualReadElementarityShell {n body iffRoot ltr rtl : ℕ} {guard l r : Formula n}
    (G : ActualMarkedFormulaRead.{u} (E:=E) nums B guard)
    (L : ActualMarkedFormulaRead.{u} (E:=E) nums B l)
    (R : ActualMarkedFormulaRead.{u} (E:=E) nums B r)
    (h : RawElementarityLogicShell (rawMem E) (nums 1) (nums 3)
      G.root L.root R.root body iffRoot ltr rtl) :
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B (guard.gImp (l.gIff r)),A.root=body := by
  obtain ⟨hL,hR,hIff,hBody⟩ := h
  obtain ⟨left,rfl⟩ := actualReadImplication H parser tags hn hb hnb L R hL
  obtain ⟨right,rfl⟩ := actualReadImplication H parser tags hn hb hnb R L hR
  obtain ⟨both,rfl⟩ := actualReadBinaryAnd H parser tags hn hb hnb left right hIff
  let equiv : ActualMarkedFormulaRead.{u} (E:=E) nums B (l.gIff r) :=
    ⟨both.root,both.typed,both.marked,fun D I id t=>(both.truth D I id t).trans (by
      simp only [Formula.realize_gAnd,Formula.realize_gImp,Formula.realize_gIff]
      tauto)⟩
  exact actualReadImplication H parser tags hn hb hnb G equiv hBody

include H parser tags hn hb hnb in
theorem actualReadClosedElementarityMatrix {n body iffRoot ltr rtl root rows : ℕ}
    {p : Formula n}
    (G : ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.finiteGraphPairs n))
    (L : ActualMarkedFormulaRead.{u} (E:=E) nums B ((p.changeTape (·+5)).renameSlots (Fin.castAdd n)))
    (R : ActualMarkedFormulaRead.{u} (E:=E) nums B (p.interpretFiniteTape.renameSlots (Fin.natAdd n)))
    (inner : RawElementarityLogicShell (rawMem E) (nums 1) (nums 3) G.root L.root R.root body iffRoot ltr rtl)
    (outer : RawFiniteUniversalTrace (rawMem E) (nums 0) (nums (n+n)) (nums (n+n+1))
      (nums 1) (nums 2) body root rows) :
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B p.finitePairElementarity,A.root=root := by
  obtain ⟨middle,rfl⟩ := actualReadElementarityShell H parser tags hn hb hnb G L R inner
  exact read_finite_universal_trace H parser tags hn hb hnb middle outer

end ActualMarkedFormulaRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actualReadClosedElementarityMatrix
