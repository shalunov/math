import IUGregoryActualNativeFixedLowerInstruction
import IUGregoryActualDirectParserPhysicalSchema
import IUGregoryActualOriginalMarkedSymbolTest
import IUGregoryActualNativeTypedMarkCore

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem FixedLowerTypedMarkedKey.local_witness
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega base x c g : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (h : FixedLowerTypedMarkedKey E nums B base x)
    (hChild : ∀ z,rawMem E z c ↔ DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3) z x)
    (hGraph : RawRunGraphOn (rawMem E) c g) :
    ∃ y w,DeltaFormula.fixedLowerRewriteInstructionF.realize (rawMem E) ![omega,x,c,g,y,w] := by
  let R := rawMem E
  have ne (i j : ℕ) (e : i≠j) : nums i≠nums j := fun eq=>e (H.nat_injective eq)
  obtain ⟨depth,typed,marked⟩ := h
  revert marked
  cases typed with
  | @atomNode d root k label args stamp =>
    intro marked
    have isMarked : RawBank.OriginalNumeralSymbol nums k label :=
      marked.root ((parser.2 (base+depth) x).1 k label args stamp)
    have numeric : ∃ j,label=nums j := by
      rcases isMarked with ⟨j,hj⟩|⟨h0,_⟩
      · exact ⟨j+1,hj.symm⟩
      · exact ⟨0,h0⟩
    obtain ⟨j,rfl⟩ := numeric
    obtain ⟨oldArgs,⟨oldFront,data,hOld,hLabel,_⟩,_⟩ := stamp
    let newLabel := nums (fixedLowerNumeralLabel j)
    obtain ⟨newFront,hFront⟩ := pair newLabel data
    obtain ⟨y,hY⟩ := pair (nums 0) newFront
    have noChildren (z : ℕ) (hz : R z c) : False := by
      have hc := (DirectPhysicalChild.at_pair hOld).mp ((hChild z).mp hz)
      simpa [ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide)] using hc
    refine ⟨y,nums 0,(DeltaFormula.realize_fixedLowerRewriteInstructionF H ext x c g y (nums 0)).mpr ?_⟩
    exact Or.inl ⟨noChildren,oldFront,nums j,newFront,newLabel,data,hOld,hLabel,hY,hFront,
      (H.fixed_lower_symbol_exact ext j newLabel).mpr rfl⟩
  | @negNode d root body hp typedBody =>
    intro _
    have hc (z : ℕ) : R z c ↔ z=body :=
      (hChild z).trans (by
        simpa [ne 1 3 (by decide)] using
          (DirectPhysicalChild.at_pair (neg:=nums 1) (binder:=nums 2) (conjunct:=nums 3) (a:=z) hp))
    obtain ⟨y,w,hLocal⟩ := actual_unary_rewrite_local_witness pair hp hc hGraph
    exact ⟨y,w,(DeltaFormula.realize_fixedLowerRewriteInstructionF H ext x c g y w).mpr
      (Or.inr (Or.inl ((DeltaFormula.realize_unaryRewriteF R 0 1 2 3 4 5
        ![nums 1,x,c,g,y,w]).mp hLocal)))⟩
  | @binderNode d root body hp typedBody =>
    intro _
    have hc (z : ℕ) : R z c ↔ z=body :=
      (hChild z).trans (by
        simpa [ne 2 3 (by decide)] using
          (DirectPhysicalChild.at_pair (neg:=nums 1) (binder:=nums 2) (conjunct:=nums 3) (a:=z) hp))
    obtain ⟨y,w,hLocal⟩ := actual_unary_rewrite_local_witness pair hp hc hGraph
    exact ⟨y,w,(DeltaFormula.realize_fixedLowerRewriteInstructionF H ext x c g y w).mpr
      (Or.inr (Or.inr (Or.inl ((DeltaFormula.realize_unaryRewriteF R 0 1 2 3 4 5
        ![nums 2,x,c,g,y,w]).mp hLocal))))⟩
  | @allNode d root body hp typedChildren =>
    intro _
    have eq : c=body := by
      apply ext
      intro z
      exact (hChild z).trans (by
        simpa [ne 3 1 (by decide),ne 3 2 (by decide)] using
          (DirectPhysicalChild.at_pair (neg:=nums 1) (binder:=nums 2) (conjunct:=nums 3) (a:=z) hp))
    have input : ModelsSetPair R x (nums 3) c := eq.symm ▸ hp
    obtain ⟨y,w,hLocal⟩ := actual_conjunction_rewrite_local_witness pair sep union input hGraph
    exact ⟨y,w,(DeltaFormula.realize_fixedLowerRewriteInstructionF H ext x c g y w).mpr
      (Or.inr (Or.inr (Or.inr ((DeltaFormula.realize_conjunctionRewriteF R 0 1 2 3 4 5
        ![nums 3,x,c,g,y,w]).mp hLocal))))⟩

/-- Produce the actual bounded fixed-five transport chart of any
well-founded intended original raw formula. No chart, operation
callback, external enumeration, or full ambient well-foundedness
is a premise. The output is a genuine physical address and the
entire chart is one actual pair packet in the same ambient model. -/
theorem actual_fixed_lower_transport_raw_run
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega base x : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (insert : HasInternalInsert (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (good : FixedLowerTypedMarkedKey E nums B base x) (ac : Acc (rawMem E) x) :
    ∃ y packet, (DeltaFormula.rawRunResultF DeltaFormula.fixedLowerRewriteInstructionF).realize
      (rawMem E) ![omega,x,y,packet] := by
  let R := rawMem E
  let down := DirectPhysicalChild R (nums 1) (nums 2) (nums 3)
  let mark := FixedLowerTypedMarkedKey E nums B base
  have close (p a : ℕ) (hp : mark p) (ha : down a p) : mark a := FixedLowerTypedMarkedKey.below H parser hp ha
  have childSet (p : ℕ) (_ : Acc down p) (hp : mark p) :
      ∃ c,∀ z,R z c ↔ down z p := by
    obtain ⟨d,typed,_⟩ := hp
    exact H.actual_typed_physical_childSet insert typed
  have localStep (p : ℕ) (_ : Acc down p) (hp : mark p) (c : ℕ) (hc : ∀ z,R z c ↔ down z p)
      (bank rows g : ℕ) (_ : RawRunChart R DeltaFormula.fixedLowerRewriteInstructionF omega bank rows)
      (graph : RawRunGraphOn R c g) (_ : ∀ i,R i g→R i rows) :
      ∃ y w,DeltaFormula.fixedLowerRewriteInstructionF.realize R ![omega,p,c,g,y,w] :=
    FixedLowerTypedMarkedKey.local_witness H ext pair sep union parser hp hc graph
  obtain ⟨y,packet,bank,rows,hPair,hChart,hValue⟩ :=
    actual_bounded_run_exists_of_accessible_good_keys R coll sep union insert pair
      DeltaFormula.fixedLowerRewriteInstructionF omega down mark close childSet localStep
      (directPhysicalChild_acc_of_raw_acc (nums 1) (nums 2) (nums 3) ac) good
  exact ⟨y,packet,(DeltaFormula.realize_rawRunResultF R DeltaFormula.fixedLowerRewriteInstructionF
    omega x y packet).mpr ⟨bank,rows,hPair,hChart,hValue⟩⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_fixed_lower_transport_raw_run
