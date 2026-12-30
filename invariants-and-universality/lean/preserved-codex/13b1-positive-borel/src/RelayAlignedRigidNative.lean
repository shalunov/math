import RelaySelectedShortSquaresNative
import RelaySelectedRigidNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The membership test on a common stock of representatives determines
both the transitive quotient and its entire quotient map. -/
theorem actual_aligned_rigid {P T U q r : M.obj}
    (tt : M.isTrans T) (tu : M.isTrans U)
    (qm : M.Map q P T) (rm : M.Map r P U)
    (qo : M.Onto q P T) (ro : M.Onto r P U)
    (same : ∀ w z, M.mem w P → M.mem z P →
      (M.mem (M.app q w) (M.app q z) ↔ M.mem (M.app r w) (M.app r z))) :
    T = U ∧ q = r := by
  obtain ⟨R,rel⟩ := M.relate T U (push P (push q (M.env r)))
    (fun a => ∃ w, M.mem w (a 2) ∧ M.atPair (a 3) w (a 0) ∧ M.atPair (a 4) w (a 1))
    (by sets16410)
  change M.Rel T U R (fun x y => ∃ w, M.mem w P ∧ M.atPair q w x ∧ M.atPair r w y) at rel
  obtain ⟨eq,agree⟩ := actual_selected_rigid tt tu rel (by
    intro x xt
    obtain ⟨w,wp,rfl⟩ := qo _ xt
    exact ⟨_,(rm.2 _ wp).1,w,wp,(qm.2 _ wp).2,(rm.2 _ wp).2⟩) (by
    intro y yu
    obtain ⟨w,wp,rfl⟩ := ro _ yu
    exact ⟨_,(qm.2 _ wp).1,w,wp,(qm.2 _ wp).2,(rm.2 _ wp).2⟩) (by
    rintro x y u v _ _ _ _ ⟨w,wp,wx,wy⟩ ⟨z,zp,zu,zv⟩
    rw [← map_at qm wx,← map_at qm zu,← map_at rm wy,← map_at rm zv]
    exact same _ _ wp zp)
  have rt : M.Map r P T := by rw [eq]; exact rm
  refine ⟨eq,M.map_ext qm rt ?_⟩
  intro w wp
  exact agree _ _ (qm.2 _ wp).1 (rm.2 _ wp).1 ⟨w,wp,(qm.2 _ wp).2,(rm.2 _ wp).2⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
