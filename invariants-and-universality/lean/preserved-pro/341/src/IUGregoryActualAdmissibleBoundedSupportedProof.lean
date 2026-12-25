import IUGregoryActualAdmissibleRawRestrictedIndexParam
import IUGregoryActualAdmissibleProofRestrictedTarget
import Mathlib.Tactic.FinCases

open Function
universe certD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- The proof source is a certified envelope with the target
actually restricted to the one supported slice. The original
target program is used to exclude junk from its physical support. -/
def RawSupportedIndexedProof {D : Type certD} (R : D→D→Prop) (q T : DeltaFormula 5)
    (left : Fin 11→D) (index typeParam width args ctx evidence : D) : Prop :=
  ∃ used inner,ModelsSetPair R evidence used inner ∧
    ∃ proof adj,ModelsSetPair R inner proof adj ∧
      RawRestrictedIndexParam R width index typeParam used adj ∧
      (∃ root envelope,ModelsSetPair R proof root envelope ∧
        RawProofTargetSupport R (fun p y z=>T.realize R ![index,typeParam,p,y,z])
          (left 6) args index envelope used) ∧
      (DeltaFormula.rawTwoSeedProofF q (DeltaFormula.fixedIndexedTheoryF
        (DeltaFormula.supportedIndexedTheoryF T))).realize R
          (Fin.append (twoSeedFixedTarget left adj width args) ![ctx,proof])

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

def rawCertifiedProofSupportF {n : ℕ} (T : DeltaFormula 5)
    (index typeParam no args proof used : Fin n) : DeltaFormula n :=
  bindActualPair proof fun up _ envelope =>
    rawProofTargetSupportF T (up index) (up typeParam) (up no) (up args) (up index) envelope (up used)

theorem realize_rawCertifiedProofSupportF {D : Type certD} (R : D→D→Prop)
    {n : ℕ} (T : DeltaFormula 5) (index typeParam no args proof used : Fin n) (v : Fin n→D) :
    (rawCertifiedProofSupportF T index typeParam no args proof used).realize R v ↔
      ∃ root envelope,ModelsSetPair R (v proof) root envelope ∧
        RawProofTargetSupport R (fun p y z=>T.realize R ![v index,v typeParam,p,y,z])
          (v no) (v args) (v index) envelope (v used) := by
  unfold rawCertifiedProofSupportF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s root t envelope
  simp only [realize_rawProofTargetSupportF,Fin.snoc_castSucc,Fin.snoc_last]

def rawRestrictedIndexedProofF {n : ℕ} (q T : DeltaFormula 5) (left : Fin 11→Fin n)
    (width args ctx proof adj : Fin n) : DeltaFormula n :=
  rawProofCertificateF (rawAdmissibleTwoSeedRuleF q (fixedIndexedTheoryF (supportedIndexedTheoryF T)))
    (twoSeedFixedTarget left adj width args) ctx proof

theorem realize_rawRestrictedIndexedProofF {D : Type certD} (R : D→D→Prop)
    {n : ℕ} (q T : DeltaFormula 5) (left : Fin 11→Fin n)
    (width args ctx proof adj : Fin n) (v : Fin n→D) :
    (rawRestrictedIndexedProofF q T left width args ctx proof adj).realize R v ↔
      (rawTwoSeedProofF q (fixedIndexedTheoryF (supportedIndexedTheoryF T))).realize R
        (Fin.append (twoSeedFixedTarget (v ∘ left) (v adj) (v width) (v args)) ![v ctx,v proof]) := by
  have keep : v ∘ twoSeedFixedTarget left adj width args =
      twoSeedFixedTarget (v ∘ left) (v adj) (v width) (v args) := by
    funext i
    fin_cases i <;> rfl
  rw [rawRestrictedIndexedProofF,realize_rawProofCertificateF,realize_rawTwoSeedProofF,keep]

def rawSupportedIndexedProofBodyF {n : ℕ} (q T : DeltaFormula 5) (left : Fin 11→Fin n)
    (index typeParam width args ctx used inner : Fin n) : DeltaFormula n :=
  bindActualPair inner fun up proof adj =>
    (rawRestrictedIndexParamF (up width) (up index) (up typeParam) (up used) adj).and
      ((rawCertifiedProofSupportF T (up index) (up typeParam) (up (left 6)) (up args) proof (up used)).and
        (rawRestrictedIndexedProofF q T (up ∘ left) (up width) (up args) (up ctx) proof adj))

theorem realize_rawSupportedIndexedProofBodyF {D : Type certD} (R : D→D→Prop)
    {n : ℕ} (q T : DeltaFormula 5) (left : Fin 11→Fin n)
    (index typeParam width args ctx used inner : Fin n) (v : Fin n→D) :
    (rawSupportedIndexedProofBodyF q T left index typeParam width args ctx used inner).realize R v ↔
      ∃ proof adj,ModelsSetPair R (v inner) proof adj ∧
        RawRestrictedIndexParam R (v width) (v index) (v typeParam) (v used) adj ∧
        (∃ root envelope,ModelsSetPair R proof root envelope ∧
          RawProofTargetSupport R (fun p y z=>T.realize R ![v index,v typeParam,p,y,z])
            (v (left 6)) (v args) (v index) envelope (v used)) ∧
        (rawTwoSeedProofF q (fixedIndexedTheoryF (supportedIndexedTheoryF T))).realize R
          (Fin.append (twoSeedFixedTarget (v ∘ left) adj (v width) (v args)) ![v ctx,proof]) := by
  unfold rawSupportedIndexedProofBodyF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s proof t adj
  have keep : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) proof) t) adj) ∘
      ((fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) ∘ left) = v ∘ left := by
    funext i
    simp only [Function.comp_apply,Fin.snoc_castSucc]
  simp only [DeltaFormula.realize,realize_rawRestrictedIndexParamF,realize_rawCertifiedProofSupportF,
    realize_rawRestrictedIndexedProofF,Fin.snoc_castSucc,Fin.snoc_last,keep]

def rawSupportedIndexedProofF {n : ℕ} (q T : DeltaFormula 5) (left : Fin 11→Fin n)
    (index typeParam width args ctx evidence : Fin n) : DeltaFormula n :=
  bindActualPair evidence fun up used inner =>
    rawSupportedIndexedProofBodyF q T (up ∘ left) (up index) (up typeParam) (up width)
      (up args) (up ctx) used inner

theorem realize_rawSupportedIndexedProofF {D : Type certD} (R : D→D→Prop)
    {n : ℕ} (q T : DeltaFormula 5) (left : Fin 11→Fin n)
    (index typeParam width args ctx evidence : Fin n) (v : Fin n→D) :
    (rawSupportedIndexedProofF q T left index typeParam width args ctx evidence).realize R v ↔
      RawSupportedIndexedProof R q T (v ∘ left) (v index) (v typeParam) (v width) (v args) (v ctx) (v evidence) := by
  unfold rawSupportedIndexedProofF RawSupportedIndexedProof
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s used t inner
  have keep : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) used) t) inner) ∘
      ((fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc) ∘ left) = v ∘ left := by
    funext i
    simp only [Function.comp_apply,Fin.snoc_castSucc]
  simp only [realize_rawSupportedIndexedProofBodyF,Fin.snoc_castSucc,Fin.snoc_last,keep,Function.comp_apply]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawSupportedIndexedProofF
