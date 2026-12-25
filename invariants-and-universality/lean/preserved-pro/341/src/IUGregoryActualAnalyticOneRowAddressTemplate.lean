import IUGregoryActualAnalyticAddressLensStock
import Mathlib.Data.Finset.Union

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical
universe addressRecipeI

/-- One precomputed literal action for each address of the true
commitment syntax. A single address follows a single conjunction
child; it never scans the entire forbidden bank. -/
inductive LiteralGammaAddressCommand
  | fixed (digit : ℕ)
  | chooseRow (row : ForbiddenCylinder) (present missing : ℕ)

noncomputable def LiteralGammaAddressCommand.eval (F : Set ForbiddenCylinder) :
    LiteralGammaAddressCommand→ℕ
  | .fixed d=>d
  | .chooseRow b y n=>if b∈F then y else n

def FixedAddressEntry.toLiteralCommand : FixedAddressEntry→LiteralGammaAddressCommand
  | .literalDigit d=>.fixed d
  | .branchDigit b yes no=>.chooseRow b yes no

theorem FixedAddressEntry.toLiteralCommand_exact
    (e : FixedAddressEntry) (F : Set ForbiddenCylinder) :
    e.toLiteralCommand.eval F=e.value F := by
  cases e <;> rfl

/-- One fixed external template, using the existing exact actual
one-test syntax proof, not re-proving that structural induction. -/
theorem analyticCommitmentSentence_exact_literal_address_template :
    ∃ T : List ℕ→LiteralGammaAddressCommand,∀ F w,
      Formula.addressDigit w (analyticCommitmentSentence F)=(T w).eval F := by
  have h := analyticCommitmentSentence_fixedAddressTemplate
  change ∀ w : List ℕ,∃ r : FixedAddressEntry,∀ F,
    Formula.addressDigit w (analyticCommitmentSentence F)=r.value F at h
  choose T ht using h
  exact ⟨fun w=>(T w).toLiteralCommand,fun F w=>(ht w F).trans
    ((T w).toLiteralCommand_exact F).symm⟩

/-- Only finitely many old forbidden rows can affect a finite set of
literal syntax-address tests. The statement is about the bank bits,
not continuity of an arbitrary parameterization into banks. -/
theorem analyticCommitmentSentence_finite_addresses_use_finite_rows
    (W : Finset (List ℕ)) :
    ∃ E : Finset ForbiddenCylinder,∀ F G : Set ForbiddenCylinder,
      (∀ b∈E,b∈F↔b∈G) → ∀ w∈W,
        Formula.addressDigit w (analyticCommitmentSentence F)=
          Formula.addressDigit w (analyticCommitmentSentence G) := by
  classical
  obtain ⟨T,ht⟩ := analyticCommitmentSentence_exact_literal_address_template
  let used (w : List ℕ) : Finset ForbiddenCylinder :=
    match T w with
    | .fixed _=>∅
    | .chooseRow b _ _=>{b}
  refine ⟨W.biUnion used,?_⟩
  intro F G agree w hw
  rw [ht F w,ht G w]
  cases eq : T w with
  | fixed d => rfl
  | chooseRow b y n =>
    have hb : b∈W.biUnion used := Finset.mem_biUnion.mpr ⟨w,hw,by simp only [used,eq,Finset.mem_singleton]⟩
    have same := agree b hb
    by_cases hF : b∈F
    · simp only [LiteralGammaAddressCommand.eval,ite_eq_left hF,ite_eq_left (same.mp hF)]
    · have hG : b∉G := fun mem=>hF (same.mpr mem)
      simp only [LiteralGammaAddressCommand.eval,ite_eq_right hF,ite_eq_right hG]

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.analyticCommitmentSentence_exact_literal_address_template
#print axioms InvariantsUniversality.GregoryFragment.analyticCommitmentSentence_finite_addresses_use_finite_rows
