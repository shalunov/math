import IUGregoryActualElementarityTheoryQEnvelopes
import IUGregoryActualSemanticReadBank
import IUGregoryActualTypedSubformulaElementaryStock

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Rows 0, 1, 2, and 3 of the external parser are logical
support, not additional physical raw formula addresses. Their exact
constant truth values make their elementarity clauses automatic. -/
theorem RawBank.original_support_finite_pair_elementarity
    {D : Type u} {B : RawBank} (wf : WellFounded B.Depends) (support : B.HasTrueSupport)
    (nums : ℕ→ℕ) {n i : ℕ} (under : i<4) (I : RelationTape D) (t : Fin 0→D) :
    ((B.formulaOfWF wf n i).recoverPhysicalAddresses nums).finitePairElementarity.realize I t := by
  let p := (B.formulaOfWF wf n i).recoverPhysicalAddresses nums
  have value (S : RelationTape D) (s : Fin n→D) : p.realize S s ↔ i=0 ∨ i=3 :=
    ((B.formulaOfWF wf n i).realize_recoverPhysicalAddresses S nums s).trans
      (RawBank.formulaOfWF_support_value wf support (addressEqualityTape nums S) n i under s)
  change p.finitePairElementarity.realize I t
  rw [show t = Fin.elim0 from Subsingleton.elim _ _]
  rw [Formula.finitePairElementarity,Formula.realize_universalClosure]
  intro ts
  rw [Formula.realize_gImp,Formula.realize_gIff,Formula.realize_renameSlots,Formula.realize_renameSlots,
    Formula.realize_interpretFiniteTape_originalTape]
  intro _
  let low : RelationTape D := fun k l s=>I k (l+5) s
  exact ((Formula.realize_changeTape low I (·+5) (fun _ _ _=>Iff.rfl) p
    (ts∘Fin.castAdd n)).trans (value low (ts∘Fin.castAdd n))).trans
    (value (FiniteTapeCodec.readOriginalTape I).interpret (ts∘Fin.natAdd n)).symm

def finitePairElementarityTheory (P : SubformulaFragment) : Set (Formula 0) :=
  {q | ∃ (n : ℕ) (p : Formula n), p ∈ P.formulas n ∧ q = p.finitePairElementarity}

/-- All printed elementarity axioms for this actual marked
subformula fragment are one native represented closed Legal
theory. There is no externally supplied codec context or
second-order assumption that its unbounded roster is admissible:
each accepted matrix row has its own true bounded witness. -/
theorem actual_native_finitePairElementarityTheory_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (rawWF : WellFounded (rawMem E)) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B 0
      (finitePairElementarityTheory (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective))) := by
  let R := rawMem E
  let P := RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective
  let q := DeltaFormula.actualElementarityTheoryQ
  have read (n out src cert : ℕ) (h : q.realize R ![omega,nums n,out,src,cert]) :
      nums n=nums 0 ∧ ∃ (m : ℕ) (f : Formula m),f∈P.formulas m ∧
        ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B f.finitePairElementarity,A.root=out :=
    H.actual_elementarity_theory_q_sound ext rawWF wf parser tags hn hb hnb h
  refine ⟨⟨omega,q,?_ ,?_ ,?_⟩⟩
  · intro n out src cert hQ
    exact H.nat_injective ((read n out src cert hQ).1)
  · intro out src cert hQ
    obtain ⟨_,m,f,hf,A,rfl⟩ := read 0 out src cert hQ
    exact ⟨A.typed,A.marked⟩
  · intro D I id t
    constructor
    · intro truth out src cert hQ
      obtain ⟨_,m,f,hf,A,rfl⟩ := read 0 out src cert hQ
      exact (A.truth D I id t).mpr (truth f.finitePairElementarity ⟨m,f,hf,rfl⟩)
    · rintro truth sentence ⟨m,f,hf,rfl⟩
      obtain ⟨raw,hRaw,rfl⟩ := hf
      obtain ⟨j,⟨hTyped,hMark⟩,rfl⟩ := hRaw
      rcases hTyped with hAux|⟨a,d,root,rfl,rfl,typed⟩
      · exact RawBank.original_support_finite_pair_elementarity wf parser.1 nums hAux (originalAddressTape nums I) t
      · have typed0 : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (a+d) 0 root :=
          typed.rebase_total_width rfl
        obtain ⟨out,cert,hQ,A,hA⟩ := H.actual_elementarity_theory_q_from_physical ext rawWF wf parser tags hn hb hnb
          pair ins coll sep union typed0 hMark
        exact (A.truth D I id t).mp (hA.symm ▸ truth out (nums (a+d)) cert hQ)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.original_support_finite_pair_elementarity
#print axioms InvariantsUniversality.GregoryFragment.actual_native_finitePairElementarityTheory_legal
