import FirstJump.SignedNames
import FirstJump.Internal.Shifted

/-! The original two-open condition in the model. Local representatives
are interchangeable by ordinary reducibility. The single pair of program
indices at a minimum works at every internal level. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace FirstJump.TransferReceiver
universe u
variable {M : Model.{u}} {x y m : Real M} {F : Real M → M.obj}
open Classical
set_option maxHeartbeats 2400000

theorem raises (ad : AD M) (map : DegreeMap F) (dom : OnCone (Internal.Above F))
    (h : Internal.Cofinal (Internal.Tested F)) : OnCone (Raises F) :=
  Internal.Shifted.iv_raises ad map dom (Transfer.Internal.cofinal_tested_iff.mp h)

/-- Use the actual object of null exceptions at each level and
arbitrary signed rational approximants. No membership in W is used. -/
theorem expanded : Internal.Tested F x ↔
    ∃ v m, F x = degree v ∧ MartinLof x m ∧ SignedNames.SignedLeftCE x m ∧
    ∃ V W, Minima.Internal.UniformOpen v V ∧ Minima.Internal.UniformOpen (jump x) W ∧
      Budget W ∧ ∀ n, OpenAt V n m ∧ ∃ A : M.obj, M.sub A (M.power M.omega) ∧
        (∀ r : Real M, M.mem r.v A ↔ OpenAt V n r ∧ ¬OpenAt W n r) ∧ FairNull M A := by
  constructor
  · rintro ⟨v,z,e,r,a,t⟩
    exact ⟨v,z,e,r,SignedNames.signed_iff.mp a,
      Minima.Internal.twoTests_iff_fairNull.mp (MinimumReceiver.tests.mpr t)⟩
  rintro ⟨v,z,e,r,a,t⟩
  exact ⟨v,z,e,r,SignedNames.signed_iff.mpr a,
    MinimumReceiver.tests.mp (Minima.Internal.twoTests_iff_fairNull.mpr t)⟩

end FirstJump.TransferReceiver
