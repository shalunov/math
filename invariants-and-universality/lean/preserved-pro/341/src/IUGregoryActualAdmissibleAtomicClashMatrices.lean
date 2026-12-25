import IUGregoryActualAdmissibleAtomicCongruence
import IUGregoryActualPairedRawRegisterBlock
import Mathlib.Tactic.FinCases

open Function
universe atomD

namespace InvariantsUniversality.GregoryFragment
open AdmissibleHenkin

def RawEqualityPathClash {D : Type atomD} (R : D→D→Prop)
    (omega zero one two yes no ctx len width roster bank x y negative : D) : Prop :=
  RawNamedEqualityPath R omega zero one two yes ctx len width roster bank x y ∧
    RawEqualityWitness R omega zero one two no ctx negative x y

def RawOrdinaryAtomicClash {D : Type atomD} (R : D→D→Prop)
    (omega zero one two yes no ctx label arity row row' input input' v v' bank : D) : Prop :=
  R label omega ∧ label≠zero ∧ R arity omega ∧
    RawSignedAtomicAt R omega zero two ctx yes row label arity input v ∧
    RawSignedAtomicAt R omega zero two ctx no row' label arity input' v' ∧
    RawAtomicArgumentsAgree R omega zero one two yes ctx arity v v' bank

namespace DeltaFormula

def rawEqualityPathClashMatrixF : DeltaFormula 14 :=
  (rawNamedEqualityPathF 0 1 2 3 4 6 7 8 9 10 11 12).and
    (rawEqualityWitnessF 0 1 2 3 5 6 13 11 12)

theorem realize_rawEqualityPathClashMatrixF {D : Type atomD} (R : D→D→Prop) (v : Fin 14→D) :
    rawEqualityPathClashMatrixF.realize R v ↔
      RawEqualityPathClash R (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
        (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) := by
  simp only [rawEqualityPathClashMatrixF,RawEqualityPathClash,DeltaFormula.realize,
    realize_rawNamedEqualityPathF,realize_rawEqualityWitnessF]

def rawOrdinaryAtomicClashMatrixF : DeltaFormula 16 :=
  (DeltaFormula.mem 7 0).and
    ((DeltaFormula.equal 7 1).neg.and
      ((DeltaFormula.mem 8 0).and
        ((rawSignedAtomicAtF 0 1 3 6 4 9 7 8 11 13).and
          ((rawSignedAtomicAtF 0 1 3 6 5 10 7 8 12 14).and
            (rawAtomicArgumentsAgreeF 0 1 2 3 4 6 8 13 14 15)))))

theorem realize_rawOrdinaryAtomicClashMatrixF {D : Type atomD} (R : D→D→Prop) (v : Fin 16→D) :
    rawOrdinaryAtomicClashMatrixF.realize R v ↔
      RawOrdinaryAtomicClash R (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
        (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) := by
  simp only [rawOrdinaryAtomicClashMatrixF,RawOrdinaryAtomicClash,DeltaFormula.realize,
    realize_rawSignedAtomicAtF,realize_rawAtomicArgumentsAgreeF]

/-- Both primitive atomic conflicts use the same physical register
harness. The optional shared block only supplies actual local data;
these literal bounded matrices check the full mathematical rule. -/
def rawAtomicClashCertificateF {n : ℕ}
    (omega zero one two yes no ctx cert : Fin n) : DeltaFormula n :=
  (bindPairedRawRegisterBlockF 0 7 omega cert ![omega,zero,one,two,yes,no,ctx]
    rawEqualityPathClashMatrixF).bOr
  (bindPairedRawRegisterBlockF 0 9 omega cert ![omega,zero,one,two,yes,no,ctx]
    rawOrdinaryAtomicClashMatrixF)

end DeltaFormula
namespace RawBank

theorem rawEqualityPathClash_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    {yes no ctx len width roster bank x y negative : ℕ} (hSign : yes≠no)
    (tested : RawEqualityPathClash (rawMem E) omega (nums 0) (nums 1) (nums 2) yes no ctx
      len width roster bank x y negative) :
    RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name) ctx := by
  intro hold
  obtain ⟨a,b,xa,yb,hEq⟩ := B.rawNamedEqualityPath_holds H wf parser ext I name hSign hold tested.1
  obtain ⟨a',b',row,p,xa',yb',hr,hTag,read⟩ := B.actual_rawEqualityWitness_exact H wf parser I name tested.2
  have ea : a=a' := H.nat_injective (xa.symm.trans xa')
  have eb : b=b' := H.nat_injective (yb.symm.trans yb')
  subst a'
  subst b'
  exact (rawSignedRowHolds_no hSign hTag).mp (hold row hr) (read.mpr hEq)

theorem rawAtomicClashCertificateF_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    {yes no ctx cert : ℕ} (hSign : yes≠no)
    (h : (DeltaFormula.rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7).realize
      (rawMem E) ![omega,nums 0,nums 1,nums 2,yes,no,ctx,cert]) :
    RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name) ctx := by
  let e : Fin 8→ℕ := ![omega,nums 0,nums 1,nums 2,yes,no,ctx,cert]
  let old : Fin 7→Fin 8 := ![0,1,2,3,4,5,6]
  let v : Fin 7→ℕ := ![omega,nums 0,nums 1,nums 2,yes,no,ctx]
  have env : e ∘ old=v := by
    funext i
    fin_cases i <;> rfl
  let R := rawMem E
  have hc : (DeltaFormula.rawAtomicClashCertificateF (n:=8) 0 1 2 3 4 5 6 7).realize R e := h
  rw [DeltaFormula.rawAtomicClashCertificateF,DeltaFormula.realize_bOr] at hc
  rcases hc with eqCase|ordinaryCase
  · obtain ⟨_,_,rs,_,_,ok⟩ := (DeltaFormula.realize_bindPairedRawRegisterBlockF H ext
      0 7 0 7 old DeltaFormula.rawEqualityPathClashMatrixF e rfl).mp eqCase
    rw [env] at ok
    have checked := (DeltaFormula.realize_rawEqualityPathClashMatrixF R (Fin.append v rs)).mp ok
    exact B.rawEqualityPathClash_sound H wf parser ext I name hSign checked
  · obtain ⟨_,_,rs,_,_,ok⟩ := (DeltaFormula.realize_bindPairedRawRegisterBlockF H ext
      0 9 0 7 old DeltaFormula.rawOrdinaryAtomicClashMatrixF e rfl).mp ordinaryCase
    rw [env] at ok
    let args := Fin.append v rs
    have checked := (DeltaFormula.realize_rawOrdinaryAtomicClashMatrixF R args).mp ok
    obtain ⟨hl,nonzero,hk,pos,neg,agree⟩ := checked
    obtain ⟨j,lab⟩ := (H.2.2 _).mp hl
    obtain ⟨k,arity⟩ := (H.2.2 _).mp hk
    cases j with
    | zero => exact (nonzero lab).elim
    | succ l =>
      rw [lab,arity] at pos neg
      rw [arity] at agree
      exact B.rawOrdinaryAtomicCongruenceClash H wf parser I name hSign pos neg agree

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.rawAtomicClashCertificateF_sound
