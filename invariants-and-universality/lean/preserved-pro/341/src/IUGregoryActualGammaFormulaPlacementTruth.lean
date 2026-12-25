import IUGregoryActualGammaFormulaPlacement
import IUGregoryActualDirectSetTruthValueUniqueness

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe gammaPlacementCarrier

def assignedOriginalGammaTape {X : Type gammaPlacementCarrier}
    (nums : ℕ→ℕ) (I : RelationTape X) : RelationTape X :=
  fun ar l t=>I ar (nums (l+1)) t

/-- Exact original same-carrier signs from complete raw placement.
The equality symbol is genuine identity; every other original
label is read at the fixed positive offset. No choice of a
different model or relaxed finite-arity reading is used. -/
theorem ActualGammaFormulaPlacement.signed_of_realize
    {X : Type gammaPlacementCarrier} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {base d x : ℕ} {p : Formula (base+d)}
    (place : ActualGammaFormulaPlacement (E:=E) nums base d p x)
    (I : RelationTape X)
    (hEq : ∀ u : Fin 2→X,I 2 (nums 0) u↔u 0=u 1)
    (t : Fin (base+d)→X) (b : Bool)
    (sign : b=true↔p.realize (assignedOriginalGammaTape nums I) t) :
    DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I d x t b := by
  induction place generalizing b with
  | @equality d x i j atom =>
    apply DirectSetTruth.atomNode atom
    exact sign.trans ((hEq (t∘![i,j])).symm)
  | @relation d x k l e atom =>
    exact .atomNode atom sign
  | negation pair _ ih =>
    have hb : (!b=true)↔¬(b=true) := by cases b <;> simp
    have c := hb.trans ((not_congr sign).trans not_not)
    have tr := ih t (!b) c
    simpa only [Bool.not_not] using (DirectSetTruth.negNode pair tr)
  | existential pair placed ih =>
    cases b with
    | true =>
      obtain ⟨v,hv⟩ := sign.mp rfl
      exact .binderYes pair (ih (Fin.snoc t v) true ⟨fun _=>hv,fun _=>rfl⟩)
    | false =>
      refine .binderNo pair (fun v=>ih (Fin.snoc t v) false ?_) placed.typed
      exact ⟨fun h=>(Bool.false_ne_true h).elim,fun h=>sign.mpr ⟨v,h⟩⟩
  | @conjunction d x c children chart pair members placed ih =>
    have typed : ∀ a,rawMem E a c →
        TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d a := by
      intro a ha
      obtain ⟨i,rfl⟩ := (members a).mp ha
      exact (placed i).typed
    cases b with
    | true =>
      refine .allYes pair ?_
      intro a ha
      obtain ⟨i,rfl⟩ := (members a).mp ha
      exact ih i t true ⟨fun _=>sign.mp rfl i,fun _=>rfl⟩
    | false =>
      have fail : ¬∀ i, (children i).realize (assignedOriginalGammaTape nums I) t :=
        fun all=>Bool.false_ne_true (sign.mpr all)
      obtain ⟨i,hi⟩ := not_forall.mp fail
      exact .allNo pair ((members (chart i)).mpr ⟨i,rfl⟩)
        (ih i t false ⟨fun h=>(Bool.false_ne_true h).elim,fun h=>(hi h).elim⟩) typed

/-- Exact equivalence, when the ambient original tag table is
already checked. The existing value-uniqueness theorem is reused. -/
theorem ActualGammaFormulaPlacement.signed_iff_realize
    {X : Type gammaPlacementCarrier} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {omega unary base d x : ℕ} {p : Formula (base+d)}
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary)
    (place : ActualGammaFormulaPlacement (E:=E) nums base d p x)
    (I : RelationTape X)
    (hEq : ∀ u : Fin 2→X,I 2 (nums 0) u↔u 0=u 1)
    (t : Fin (base+d)→X) (b : Bool) :
    DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I d x t b ↔
      (b=true↔p.realize (assignedOriginalGammaTape nums I) t) := by
  constructor
  · intro sign
    let c := decide (p.realize (assignedOriginalGammaTape nums I) t)
    have ec : c=true↔p.realize (assignedOriginalGammaTape nums I) t := decide_eq_true_iff
    have tc := place.signed_of_realize I hEq t c ec
    have diff : nums 1≠nums 2 := fun h=>(by decide : (1 : ℕ)≠2) (H.nat_injective h)
    have eq := DirectSetTruth.value_unique H tags hn hb diff sign c tc
    exact eq.symm ▸ ec
  · exact place.signed_of_realize I hEq t b

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.ActualGammaFormulaPlacement.signed_of_realize
#print axioms InvariantsUniversality.GregoryFragment.ActualGammaFormulaPlacement.signed_iff_realize
