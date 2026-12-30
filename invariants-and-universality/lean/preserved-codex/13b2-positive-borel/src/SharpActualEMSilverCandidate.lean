import B2IndexedSupply
import SharpActualEMSilverValidator
import SharpActualEMEveryLength
import SharpActualEMCompatibilityAtoms
import SharpActualEMTupleFailure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {x α X R β f B T u : V.obj} {J : V.obj → Prop}

/-- Both branches construct a genuine set-coded diagram with literal
marked cuts. Acceptance is an equivalence with the outstanding tests. -/
theorem sharp_actual_em_theta_candidate
    (mark : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ σ τ L D y, let w := sharpEMWordWitness V γ σ τ L D
      let P := sharpEMWordPoint V A w
      ((sharpEMBoundedMark V x ∧ A = x ∧ y = w ∧ σ = τ ∧ L = D) ∨
       (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
      V.sub β γ ∧ SharpEMCandidateFacts V A γ w ∧
      (∃ i a W U g Fixed Key Words Z I Y, J i ∧ J a ∧ P i ∧
        sharpEMWordRows V A γ σ τ L D i a W U g Fixed Key Words Z I Y) ∧
      (silverAt V sharpEMTheta x y ↔ sharpEMSliceSteps V A P) := by
  obtain ⟨A,γ,σ,τ,L,D,y,form,bb,h,rows,read⟩ := sharp_actual_em_receiver_candidate mark hx tail
  exact ⟨A,γ,σ,τ,L,D,y,form,bb,h,rows,(sharp_actual_em_silver_at V sharpEMValidator x y).trans read⟩

theorem sharp_actual_em_theta_bounded {x : V.obj}
    (bx : sharpEMBoundedMark V x) :
    (∃ y, silverAt V sharpEMTheta x y) ↔
      ∃ γ w, SharpEMCandidateFacts V x γ w ∧ sharpEMSliceSteps V x (sharpEMWordPoint V x w) := by
  constructor
  · rintro ⟨w,hw⟩
    have ok := (sharp_actual_em_validator_bounded bx).mp
      ((sharp_actual_em_silver_at V sharpEMValidator x w).mp hw)
    obtain ⟨γ,og,xg,points⟩ := ok.1
    have h : SharpEMCandidateFacts V x γ w := ⟨og,xg,points,ok.2.1⟩
    exact ⟨γ,w,h,h.check.mp ok⟩
  · rintro ⟨_,w,h,test⟩
    exact ⟨w,(sharp_actual_em_silver_at V sharpEMValidator x w).mpr
      ((sharp_actual_em_validator_bounded bx).mpr (h.check.mpr test))⟩

/-- This describes all accepted diagrams. The unbounded case uses the
coding relation in the fixed validator. No equality to an arbitrary
choice of an input code is assumed in the forward direction. -/
theorem sharp_actual_em_theta_exists (V : ZFCModel.{0}) (x : V.obj) :
    (∃ y, silverAt V sharpEMTheta x y) ↔
      ∃ A γ w, ((sharpEMBoundedMark V x ∧ A = x) ∨ (¬ sharpEMBoundedMark V x ∧ sharpEMCodes V A x)) ∧
        SharpEMCandidateFacts V A γ w ∧ sharpEMSliceSteps V A (sharpEMWordPoint V A w) := by
  constructor
  · rintro ⟨y,hy⟩
    rcases (sharp_actual_em_theta_at V x y).mp hy with ⟨bx,ok⟩|⟨nb,A,w,_,code,ok⟩
    · obtain ⟨γ,og,xg,points⟩ := ok.1
      have h : SharpEMCandidateFacts V x γ y := ⟨og,xg,points,ok.2.1⟩
      exact ⟨x,γ,y,.inl ⟨bx,rfl⟩,h,h.check.mp ok⟩
    · obtain ⟨γ,og,ag,points⟩ := ok.1
      have h : SharpEMCandidateFacts V A γ w := ⟨og,ag,points,ok.2.1⟩
      exact ⟨A,γ,w,.inr ⟨nb,code⟩,h,h.check.mp ok⟩
  · rintro ⟨A,γ,w,form,h,test⟩
    rcases form with ⟨bx,rfl⟩|⟨nb,code⟩
    · exact ⟨w,(sharp_actual_em_theta_at V A w).mpr (.inl ⟨bx,h.check.mpr test⟩)⟩
    · exact ⟨_,(sharp_actual_em_theta_at V x _).mpr (.inr ⟨nb,A,w,rfl,code,h.check.mpr test⟩)⟩

theorem sharp_actual_em_theta_marked_exact (V : ZFCModel.{0}) :
    validateMarked V sharpEMTheta ↔
      ∀ x α X R β f B T u J, Marked V α X R β f B T u x →
        sharpLiteralConstructible V B x →
        forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β →
        ∃ A γ w, ((sharpEMBoundedMark V x ∧ A = x) ∨ (¬ sharpEMBoundedMark V x ∧ sharpEMCodes V A x)) ∧
          SharpEMCandidateFacts V A γ w ∧ sharpEMSliceSteps V A (sharpEMWordPoint V A w) := by
  unfold validateMarked
  simp only [sharp_actual_em_theta_exists]
end IU13B2.Dyadic.InternalTree.Loom
