import RelaySeedLosQuantifierNative
import RelaySeedIntrinsicExtensionalNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

def SeedTest (M : ZFCModel.{0}) (D C : M.obj) (P : M.obj → Prop) :=
  ∀ x, M.mem x C ↔ M.mem x D ∧ P x

theorem seed_accepted_iff_of_test {D F C : M.obj} {P : M.obj → Prop}
    (c : SeedTest M D C P) :
    SeedAccepted M D F P ↔ M.mem C F := by
  constructor
  · rintro ⟨B,b,h⟩
    have eq : B = C := M.laws.ext _ _ (fun x => (h _).trans (c _).symm)
    exact eq ▸ b
  · exact fun h => ⟨C,h,c⟩

theorem intrinsic_seed_test_neg {D F C : M.obj} {P : M.obj → Prop}
    (uf : SeedUltra M D F) (c : SeedTest M D C P) :
    SeedAccepted M D F (fun x => ¬ P x) ↔ ¬ SeedAccepted M D F P := by
  obtain ⟨B,b⟩ := M.cut D (M.env C) (fun q => ¬ M.mem (q 0) (q 1)) (by sets16410)
  change ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x C at b
  have test : SeedTest M D B (fun x => ¬ P x) := by
    intro x
    exact (b _).trans (and_congr_right fun xd =>
      ⟨fun h px => h ((c _).mpr ⟨xd,px⟩),fun h xc => h ((c _).mp xc).2⟩)
  rw [seed_accepted_iff_of_test c,seed_accepted_iff_of_test test]
  exact uf.complement _ _ (fun x xx => ((c _).mp xx).1) b

theorem intrinsic_seed_test_meet {D F C B : M.obj} {P Q : M.obj → Prop}
    (uf : SeedFilter M D F) (c : SeedTest M D C P) (b : SeedTest M D B Q) :
    SeedAccepted M D F (fun x => P x ∧ Q x) ↔ SeedAccepted M D F P ∧ SeedAccepted M D F Q := by
  obtain ⟨A,a⟩ := M.cut C (M.env B) (fun q => M.mem (q 0) (q 1)) (by sets16410)
  change ∀ x, M.mem x A ↔ M.mem x C ∧ M.mem x B at a
  have sa : SeedTest M D A (fun x => P x ∧ Q x) := by
    intro x
    exact (a _).trans ⟨fun ⟨xc,xb⟩ => ⟨((c _).mp xc).1,((c _).mp xc).2,((b _).mp xb).2⟩,
      fun ⟨xd,xp,xq⟩ => ⟨(c _).mpr ⟨xd,xp⟩,(b _).mpr ⟨xd,xq⟩⟩⟩
  rw [seed_accepted_iff_of_test c,seed_accepted_iff_of_test b,seed_accepted_iff_of_test sa]
  exact ⟨fun h => ⟨uf.up _ _ h (fun x xx => ((a _).mp xx).1) (fun x xx => ((c _).mp xx).1),
    uf.up _ _ h (fun x xx => ((a _).mp xx).2) (fun x xx => ((b _).mp xx).1)⟩,
    fun ⟨cf,bf⟩ => uf.meet _ _ _ cf bf a⟩

end IU13B2.Dyadic.InternalTree.Loom
