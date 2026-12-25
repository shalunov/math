import IUGregoryActualAdmissibleCertificateRootRead
import IUGregoryActualAdmissibleTwoSeedRuleMatrix
import Mathlib.Tactic.FinCases

open Function
universe soundD

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

/-- One bounded program on the actual data of both source theories,
one finite sequent, and its physical certificate. The latter is
the only existential proof witness in the consequence construction. -/
def rawTwoSeedProofF (base target : DeltaFormula 5) : DeltaFormula 16 :=
  rawProofCertificateF (rawAdmissibleTwoSeedRuleF base target) (Fin.castAdd 2)
    (Fin.castSucc (Fin.last 14)) (Fin.last 15)

theorem realize_rawTwoSeedProofF {D : Type soundD} (R : D→D→Prop)
    (base target : DeltaFormula 5) (fixed : Fin 14→D) (ctx cert : D) :
    (rawTwoSeedProofF base target).realize R (Fin.append fixed ![ctx,cert]) ↔
      AdmissibleHenkin.RawProofCertificate R
        (fun j e c=>(rawAdmissibleTwoSeedRuleF base target).realize R
          (Fin.snoc (Fin.snoc (Fin.snoc fixed j) e) c)) ctx cert := by
  have old : Fin.append fixed ![ctx,cert] ∘ (Fin.castAdd 2 : Fin 14→Fin 16)=fixed := by
    funext i
    exact Fin.append_left fixed ![ctx,cert] i
  have ctxSlot : (Fin.append fixed ![ctx,cert] : Fin 16→D) (Fin.castSucc (Fin.last 14))=ctx := by
    change (Fin.append fixed ![ctx,cert]) (Fin.natAdd 14 (0:Fin 2))=ctx
    exact Fin.append_right fixed ![ctx,cert] 0
  have certSlot : (Fin.append fixed ![ctx,cert] : Fin 16→D) (Fin.last 15)=cert := by
    change (Fin.append fixed ![ctx,cert]) (Fin.natAdd 14 (1:Fin 2))=cert
    exact Fin.append_right fixed ![ctx,cert] 1
  simp only [rawTwoSeedProofF,realize_rawProofCertificateF,old,ctxSlot,certSlot]

end DeltaFormula
namespace AdmissibleHenkin

/-- Full semantic soundness of the actual bounded proof code. This
runs induction down physical membership, reads the realized local
rule, and applies the arbitrary-model signed rule exactly. Its
conclusion is unconditionally sound; completeness is separate. -/
theorem actual_rawTwoSeedProof_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n m : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    {Γ : Set (Formula n)} {Target : Set (Formula m)}
    (A : ActualOriginalAdmittedTheory.{soundD} (E:=E) nums B n Γ)
    (T : ActualOriginalAdmittedTheory.{soundD} (E:=E) nums B m Target)
    {D : Type soundD} (I : RelationTape D) (base : Fin n→ℕ) (typed : Fin m→ℕ)
    {yes no fixed baseArgs targetArgs baseGraph targetGraph ctx cert : ℕ} (hSign : yes≠no)
    (baseIn : ∀ i,rawMem E (nums (base i)) fixed)
    (targetIn : ∀ i,rawMem E (nums (typed i)) fixed)
    (basePair : ModelsSetPair (rawMem E) baseArgs (nums n) baseGraph)
    (targetPair : ModelsSetPair (rawMem E) targetArgs (nums m) targetGraph)
    (baseTable : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val)
      (fun i=>nums (base i)) baseGraph)
    (targetTable : ModelsIndexGraph (rawMem E) (fun i : Fin m=>nums i.val)
      (fun i=>nums (typed i)) targetGraph)
    (checked : (DeltaFormula.rawTwoSeedProofF A.q T.q).realize (rawMem E)
      (Fin.append (![omega,nums 0,nums 1,nums 2,nums 3,yes,no,fixed,A.param,nums n,baseArgs,
        T.param,nums m,targetArgs] : Fin 14→ℕ) ![ctx,cert])) :
    ∀ names,NamedTwoSeedHolds I Γ Target base typed names →
      RawSignedContextCloses (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) ctx := by
  let v : Fin 14→ℕ :=
    ![omega,nums 0,nums 1,nums 2,nums 3,yes,no,fixed,A.param,nums n,baseArgs,T.param,nums m,targetArgs]
  have root := (DeltaFormula.realize_rawTwoSeedProofF (rawMem E) A.q T.q v ctx cert).mp checked
  let result (j : ℕ) := ∀ names,NamedTwoSeedHolds I Γ Target base typed names →
    RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) j
  apply root.sound rawWF result
  intro j e c hRule hChildren
  have same : Fin.snoc (Fin.snoc (Fin.snoc v j) e) c =
      (![omega,nums 0,nums 1,nums 2,nums 3,yes,no,fixed,A.param,nums n,baseArgs,T.param,nums m,targetArgs,
        j,e,c] : Fin 17→ℕ) := by
    funext i
    fin_cases i <;> rfl
  rw [same] at hRule
  exact rawAdmissibleTwoSeedRuleF_sound H wf parser tags hn hb hnb ext pair A T I base typed
    hSign baseIn targetIn basePair targetPair baseTable targetTable hRule hChildren

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawTwoSeedProofF
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_rawTwoSeedProof_sound
