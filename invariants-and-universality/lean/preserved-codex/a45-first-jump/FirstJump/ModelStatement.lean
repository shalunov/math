import FirstJump.ExactNames
import FirstJump.StatementAudit

/-! Reconcile clause order, local representatives and the exact rational
and measure quantifiers with the independently expanded statement. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.StatementAudit
noncomputable section
namespace FirstJump.ModelStatement
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

theorem shared : Internal.Cofinal (Internal.Shared F) ↔ II F := by
  constructor
  · intro p b
    obtain ⟨x,t,y,r,e,m,l,k⟩ := p b
    exact ⟨x,t,y,e,r,m,l,k⟩
  intro p b
  obtain ⟨x,t,y,e,r,m,l,k⟩ := p b
  exact ⟨x,t,y,r,e,m,l,k⟩

theorem nonbase : Internal.Cofinal (Internal.Nonbase F) ↔ III F := by
  constructor
  · intro p b
    obtain ⟨x,t,y,d,e,l,k,a⟩ := p b
    exact ⟨x,t,y,e,d,l,k,a⟩
  intro p b
  obtain ⟨x,t,y,e,d,l,k,a⟩ := p b
  exact ⟨x,t,y,d,e,l,k,a⟩

theorem tested : Internal.Cofinal (Internal.Tested F) ↔ IV F :=
  Transfer.Internal.cofinal_tested_iff.trans (iv_exact F)

/-- The signed name may depend on the input and random. Each local
representative computes an enumeration, with no conversion index given. -/
def SignedIV (F : Real M → M.obj) :=
  Often fun y => ∃ m, ML y m ∧ ExactNames.LeftCE y m ∧
    ∀ v : Real M, F y = degree v → Tests y v m

theorem signed (f : DegreeMap F) : IV F ↔ SignedIV F := by
  apply (iv_any_representative f).trans
  have name (x m : Real M) : IncreasingName x m ↔ ExactNames.LeftCE x m :=
    Transfer.Internal.leftCE_iff_rational.symm.trans ExactNames.iff
  unfold Often SignedIV
  simp only [name]
  exact Iff.rfl

theorem criteria : Internal.Criteria F ↔ Four F := by
  unfold Internal.Criteria Four
  rw [shared,nonbase,tested]
  change ((I F ↔ II F) ∧ (II F ↔ III F) ∧ (III F ↔ IV F)) ↔ _
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,a.trans b,(a.trans b).trans c⟩
  rintro ⟨a,b,c⟩
  exact ⟨a,a.symm.trans b,b.symm.trans c⟩

theorem comparison : Internal.ADTheorem.{u} ↔ TheoremOne.{u} :=
  ⟨fun h M a d F f l => criteria.mp (h M a d F f l),
   fun h M a d F f l => criteria.mpr (h M a d F f l)⟩

theorem corollary : Internal.ADInterval.{u} ↔ Corollary.{u} := Iff.rfl

end FirstJump.ModelStatement
