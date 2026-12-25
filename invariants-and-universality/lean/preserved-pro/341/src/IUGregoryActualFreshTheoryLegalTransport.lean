import IUGregoryActualFreshTheoryMatrix
import IUGregoryActualAbsoluteNamedRenamingMap
import IUGregoryActualTypedOriginalReadback
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryAdmissibleIndexedCommitment

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

private theorem freshSlot_depth_zero (n : ℕ) :
    insertFreshArgumentSlot n 0 = (Fin.castSucc : Fin n→Fin (n+1)) := by
  funext i
  apply Fin.ext
  have h : i.val<n := i.isLt
  rw [insertFreshArgumentSlot_val,ite_eq_left h]
  rfl

private theorem realize_absolute_rename_theory {D : Type u} {n m : ℕ}
    (I : RelationTape D) (Γ : Set (Formula n)) (assign : Fin n→Fin m) (t : Fin m→D) :
    theoryRealizes ((fun p : Formula n=>p.renameSlots assign) '' Γ) I t ↔
      theoryRealizes Γ I (t∘assign) := by
  constructor
  · intro h f hf
    have read := h (f.renameSlots assign) ⟨f,hf,rfl⟩
    exact (f.realize_renameSlots I _ _).mp read
  · intro h f hf
    obtain ⟨p,hp,rfl⟩ := hf
    exact (p.realize_renameSlots I _ _).mpr (h p hp)

namespace ActualOriginalAdmittedTheory

/-- Actual fresh lifting of a whole admissible theory. The Boolean
program reads the exact old row at its old numeral width and
one actual bounded fresh-rewrite certificate. The old truth is
read on the restriction of the one incoming tuple. -/
theorem mapped_rename_legal_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n m map : ℕ} {Γ : Set (Formula n)}
    (O : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (rawWF : WellFounded (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (assign : Fin n→Fin m) (slot : ∀ d,Fin (n+d)→Fin (m+d)) (scalar : ℕ→ℕ)
    (slotZero : slot 0=assign) (slotRead : ∀ d (i : Fin (n+d)),scalar i.val=(slot d i).val)
    (snocLaw : ∀ (D : Type u) d (t : Fin (m+d)→D) a,Fin.snoc t a ∘ slot (d+1)=Fin.snoc (t∘slot d) a)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (scalar i)) map) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B m
      ((fun p : Formula n=>p.renameSlots assign) '' Γ)) := by
  let R := rawMem E
  obtain ⟨runPar,hRunPar⟩ := pair omega map
  obtain ⟨tail,hTail⟩ := pair (nums m) runPar
  obtain ⟨middle,hMiddle⟩ := pair (nums n) tail
  obtain ⟨param,hParam⟩ := pair O.param middle
  have params : RawFreshTheoryParameters R param O.param (nums n) (nums m) runPar :=
    ⟨middle,tail,hParam,hMiddle,hTail⟩
  let q := DeltaFormula.actualFreshTheoryF O.q
  let run := DeltaFormula.rawRunResultF DeltaFormula.freshMappedSyntaxInstructionF
  have read (width out evidence cert : ℕ) :
      q.realize R ![param,nums width,out,evidence,cert] ↔
        nums width=nums m ∧
        ∃ x tail y z,ModelsSetPair R evidence x tail ∧ ModelsSetPair R tail y z ∧
          O.q.realize R ![O.param,nums n,x,y,z] ∧ run.realize R ![runPar,x,out,cert] :=
    DeltaFormula.realize_actualFreshTheoryF R O.q params (nums width) out evidence cert
  have done {out evidence cert : ℕ} (h : q.realize R ![param,nums m,out,evidence,cert]) :
      ∃ x y z,O.q.realize R ![O.param,nums n,x,y,z] ∧ run.realize R ![runPar,x,out,cert] := by
    obtain ⟨_,x,tail,y,z,_,_,old,moved⟩ := (read m out evidence cert).mp h
    exact ⟨x,y,z,old,moved⟩
  have movedRow {D : Type u} (I : RelationTape D) {x y z out cert : ℕ}
      (old : O.q.realize R ![O.param,nums n,x,y,z]) (moved : run.realize R ![runPar,x,out,cert]) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) m 0 out ∧
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) m (out+4) ∧
        ∀ t : Fin m→D,OriginalPhysicalTrue (E:=E) nums m I 0 out t ↔
          OriginalPhysicalTrue (E:=E) nums n I 0 x (t∘slot 0) := by
    obtain ⟨typed,marked⟩ := O.typedMarked x y z old
    have readback := actual_mapped_transport_raw_readback H ext parser tags hn hb hnb hRunPar
      slot scalar slotRead (snocLaw D) hMap
      (rawWF.apply x) I moved
    exact readback 0 typed marked
  refine ⟨⟨param,q,?_ ,?_ ,?_⟩⟩
  · intro width out evidence cert h
    exact H.nat_injective ((read width out evidence cert).mp h).1
  · intro out evidence cert h
    obtain ⟨x,y,z,old,moved⟩ := done h
    obtain ⟨typed,marked,_⟩ := movedRow (fun _ _ _=>False : RelationTape (ULift.{u} Unit)) old moved
    exact ⟨typed,marked⟩
  · intro D I identity t
    rw [realize_absolute_rename_theory]
    rw [O.semantic D I identity (t∘assign)]
    constructor
    · intro original out evidence cert h
      obtain ⟨x,y,z,old,moved⟩ := done h
      have truth := (movedRow I old moved).2.2 t
      rw [slotZero] at truth
      exact truth.mpr (original x y z old)
    · intro translated x y z old
      obtain ⟨typed,marked⟩ := O.typedMarked x y z old
      obtain ⟨out,cert,moved⟩ := actual_mapped_transport_raw_run H ext pair coll sep union ins parser
        hRunPar slot scalar slotRead hMap ⟨0,typed,marked⟩ (rawWF.apply x)
      obtain ⟨oldTail,hOldTail⟩ := pair y z
      obtain ⟨evidence,hEvidence⟩ := pair x oldTail
      have hNew := (read m out evidence cert).mpr
        ⟨rfl,x,oldTail,y,z,hEvidence,hOldTail,old,moved⟩
      have truth := (movedRow I old moved).2.2 t
      rw [slotZero] at truth
      exact truth.mp (translated out evidence cert hNew)

/-- Same actual Legal fresh type, with the new last base slot
left free and every bound slot still at its proper depth. -/
theorem fresh_lift_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ} {Γ : Set (Formula n)}
    (O : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (rawWF : WellFounded (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E)) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B (n+1) (theoryWithFreshType Γ ∅)) := by
  obtain ⟨map,hMap⟩ := H.actual_fresh_absolute_graph ext pair coll sep n
  have fresh := O.mapped_rename_legal_exists parser H tags hn hb hnb ext rawWF pair coll sep union ins
    (Fin.castSucc : Fin n→Fin (n+1)) (insertFreshArgumentSlot n) (freshAbsoluteIndex n)
    (freshSlot_depth_zero n) (fun d i=>(insertFreshArgumentSlot_val n d i).symm)
    (fun _=>snoc_comp_insertFreshArgumentSlot n) hMap
  simpa only [theoryWithFreshType,empty_union] using fresh

theorem actual_named_rename_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n m : ℕ} {Γ : Set (Formula n)}
    (O : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (rawWF : WellFounded (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (j : Fin n→Fin m) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B m ((fun p : Formula n=>p.renameSlots j) '' Γ)) := by
  obtain ⟨map,hMap⟩ := H.actual_absolute_named_graph ext pair coll sep ins j
  exact O.mapped_rename_legal_exists parser H tags hn hb hnb ext rawWF pair coll sep union ins
    j (namedArgumentSlots j) (absoluteNamedIndex j) (namedArgumentSlots_zero j) (fun _ _=>rfl)
    (fun _=>snoc_comp_namedArgumentSlots j) hMap

/-- Insert the fresh real name and its exact physical equality
diagram in one admissible theory. No new relation sign is
imposed by this move. -/
theorem append_named_point_legal
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ} {Γ : Set (Formula n)}
    (O : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (rawWF : WellFounded (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (names : Fin n→D) (a : D)
    (eq : ActualOriginalAdmittedTheory.{u} (E:=E) nums B (n+1)
      {Formula.nameEqualityDiagram (Fin.snoc names a)}) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B (n+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc names a)) (theoryWithFreshType Γ ∅))) := by
  obtain ⟨moved⟩ := O.fresh_lift_exists parser H tags hn hb hnb ext rawWF pair coll sep union ins
  obtain ⟨all⟩ := eq.union_exists moved pair
  have e : {Formula.nameEqualityDiagram (Fin.snoc names a)} ∪ theoryWithFreshType Γ ∅ =
      insert (Formula.nameEqualityDiagram (Fin.snoc names a)) (theoryWithFreshType Γ ∅) := by
    ext p
    simp
  exact ⟨e ▸ all⟩

end ActualOriginalAdmittedTheory
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.fresh_lift_exists
#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.append_named_point_legal
