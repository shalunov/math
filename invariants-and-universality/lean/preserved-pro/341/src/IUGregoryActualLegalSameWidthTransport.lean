import IUGregoryActualSemanticReadBank
import IUGregoryActualCommonSaturationTransport
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

/-- Convert between the legal-theory layout (parameter, width) and
the indexed decoder layout (index, parameter). No proof arguments
or root addresses are swapped. -/
def swapLegalParameterWidth (q : DeltaFormula 5) : DeltaFormula 5 :=
  q.relabelSlots ![1,0,2,3,4]

theorem realize_swapLegalParameterWidth {D : Type u} (R : D→D→Prop)
    (q : DeltaFormula 5) (a b p y z : D) :
    q.swapLegalParameterWidth.realize R ![a,b,p,y,z] ↔ q.realize R ![b,a,p,y,z] := by
  rw [swapLegalParameterWidth,realize_relabelSlots]
  rw [show (![a,b,p,y,z] : Fin 5→D) ∘ (![1,0,2,3,4] : Fin 5→Fin 5) = ![b,a,p,y,z] by
    funext j
    fin_cases j <;> rfl]

end DeltaFormula

namespace ActualOriginalAdmittedTheory

/-- Turn an actual bounded same-width formula translation into one
actual Legal theory in the new semantics. Old theory width stays
the exact real numeral, the moved roots are physically represented
by the genuine evidence matrix, and the selected external assignment
does not change. The logical translator is not asked to preserve a
syntactic choice of enumeration of a raw conjunction. -/
theorem move_same_width_semantics
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n : ℕ} {B : RawBank}
    {Γ Λ : Set (Formula n)} (A : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (run : DeltaFormula 4) (packet : ℕ)
    (translate : ∀ D : Type u,RelationTape D→RelationTape D)
    (theoryMeaning : ∀ (D : Type u) (I : RelationTape D) (t : Fin n→D),
      theoryRealizes Λ I t ↔ theoryRealizes Γ (translate D I) t)
    (total : ∀ p y z,A.q.realize (rawMem E) ![A.param,nums n,p,y,z] →
      ∃ out cert,run.realize (rawMem E) ![packet,p,out,cert])
    (correct : ∀ p y z out cert,A.q.realize (rawMem E) ![A.param,nums n,p,y,z] →
      run.realize (rawMem E) ![packet,p,out,cert] →
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4) ∧
      ∀ (D : Type u) (I : RelationTape D) (t : Fin n→D),
        (B.markedSelectedFormula wf nums n out).realize I t ↔
        (B.markedSelectedFormula wf nums n p).realize (translate D I) t) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Λ) := by
  let R := rawMem E
  let T : ActualOriginalIndexedTheory (E:=E) nums B n omega := {
    typeParam := A.param
    q := A.q.swapLegalParameterWidth
    typedMarked := by
      intro i hi p y z h
      obtain ⟨m,rfl⟩ := (H.2.2 i).mp hi
      have source := (DeltaFormula.realize_swapLegalParameterWidth R A.q (nums m) A.param p y z).mp h
      have hm := A.width_exact m p y z source
      subst m
      exact A.typedMarked p y z source
  }
  obtain ⟨param,hParam⟩ := pair A.param packet
  have typedOut (i p y z out cert : ℕ) (hi : R i omega)
      (h : T.q.realize R ![i,T.typeParam,p,y,z])
      (certified : run.realize R ![packet,p,out,cert]) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4) := by
    obtain ⟨m,rfl⟩ := (H.2.2 i).mp hi
    have source := (DeltaFormula.realize_swapLegalParameterWidth R A.q (nums m) A.param p y z).mp h
    have hm := A.width_exact m p y z source
    subst m
    exact ⟨(correct p y z out cert source certified).1,(correct p y z out cert source certified).2.1⟩
  let U := T.movedByActualPacket run param packet hParam typedOut
  let q := U.q.swapLegalParameterWidth
  have rawRoot (m out : ℕ) :
      (∃ y z,q.realize R ![param,nums m,out,y,z]) ↔
        ∃ p y z cert,A.q.realize R ![A.param,nums m,p,y,z] ∧
          run.realize R ![packet,p,out,cert] := by
    have step : (∃ y z,q.realize R ![param,nums m,out,y,z]) ↔ out∈U.typeRoots (nums m) := by
      constructor <;> rintro ⟨y,z,h⟩
      · exact ⟨y,z,(DeltaFormula.realize_swapLegalParameterWidth R U.q param (nums m) out y z).mp h⟩
      · exact ⟨y,z,(DeltaFormula.realize_swapLegalParameterWidth R U.q param (nums m) out y z).mpr h⟩
    refine step.trans ((T.movedByActualPacket_roots run param packet hParam pair typedOut
      (nums m) out).trans ?_)
    constructor <;> rintro ⟨p,y,z,cert,old,hRun⟩
    · exact ⟨p,y,z,cert,
        (DeltaFormula.realize_swapLegalParameterWidth R A.q (nums m) A.param p y z).mp old,hRun⟩
    · exact ⟨p,y,z,cert,
        (DeltaFormula.realize_swapLegalParameterWidth R A.q (nums m) A.param p y z).mpr old,hRun⟩
  have typedNew (out y z : ℕ) (h : q.realize R ![param,nums n,out,y,z]) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4) := by
    have hnOmega : R (nums n) omega := (H.2.2 _).mpr ⟨n,rfl⟩
    exact U.typedMarked (nums n) hnOmega out y z
      ((DeltaFormula.realize_swapLegalParameterWidth R U.q param (nums n) out y z).mp h)
  refine ⟨⟨param,q,?_,typedNew,?_⟩⟩
  · intro m out y z h
    obtain ⟨p,y',z',_,hQ,_⟩ := (rawRoot m out).mp ⟨y,z,h⟩
    exact A.width_exact m p y' z' hQ
  · intro D I id t
    let oldTape := translate D (originalAddressTape nums I)
    let oldRaw := addressEqualityTape nums oldTape
    have oldEq : ∀ v : Fin 2→D,oldRaw 2 (nums 0) v ↔ v 0=v 1 :=
      fun v=>addressEqualityTape_at nums H.nat_injective oldTape 0 v
    have original : originalAddressTape nums oldRaw=oldTape := by
      funext k l v
      exact propext (addressEqualityTape_at nums H.nat_injective oldTape (l+1) v)
    have semanticOld := A.semantic D oldRaw oldEq t
    rw [original] at semanticOld
    rw [theoryMeaning D (originalAddressTape nums I) t,semanticOld]
    have transported (p y z out cert : ℕ) (hQ : A.q.realize R ![A.param,nums n,p,y,z])
        (hRun : run.realize R ![packet,p,out,cert]) :
        DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 out t true ↔
          DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n oldRaw 0 p t true := by
      obtain ⟨oldTyped,oldMarked⟩ := A.typedMarked p y z hQ
      obtain ⟨newTyped,newMarked,read⟩ := correct p y z out cert hQ hRun
      have oldRead := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb
        oldTyped oldMarked oldRaw oldEq t
      rw [original] at oldRead
      exact (B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb
        newTyped newMarked I id t).trans ((read D (originalAddressTape nums I) t).trans oldRead.symm)
    constructor
    · intro good out y z h
      obtain ⟨p,y',z',cert,hQ,hRun⟩ := (rawRoot n out).mp ⟨y,z,h⟩
      exact (transported p y' z' out cert hQ hRun).mpr (good p y' z' hQ)
    · intro good p y z hQ
      obtain ⟨out,cert,hRun⟩ := total p y z hQ
      obtain ⟨y',z',moved⟩ := (rawRoot n out).mpr ⟨p,y,z,cert,hQ,hRun⟩
      exact (transported p y z out cert hQ hRun).mp (good out y' z' moved)

end ActualOriginalAdmittedTheory
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_swapLegalParameterWidth
#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.move_same_width_semantics
