import IU4101MatchingCertificate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101SignedBasis IU4101FiniteBasis IU4101RenderedObservation IU4102.Native Classical
noncomputable section
namespace IU4101TypedGuardTests
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 100000000
set_option maxRecDepth 23000

def usable (P : RawPlan M) (i k n m : M.obj) : Prop :=
  M.mem i P.a ∧ M.mem k M.omega ∧ M.mem n M.omega ∧
    ((IU4102.void i ∨ IU4102.lim i) → M.mem m M.omega)

/-- Genuine positive observations are well typed even if the
original coordinate table includes an unsupported unused entry.
Such malformed entries are constant false on all original X,
not hidden merely by a positivity filter. -/
theorem actual_test_typed {P : RawPlan M} {x i k n m : M.obj}
    (hx : M.mem x P.X) (hit : RawTest x i k n m) : usable P i k n m := by
  let raw := (P.raw _).mp hx
  obtain ⟨f,q,fi,kq,t⟩ := hit
  rcases t with ⟨u,h⟩|⟨⟨j,ji⟩,h⟩
  · rcases u with z|l
    · have gf := raw.base _ _ fi z
      have qg := IU4103.typed gf kq
      have hh := IU4103.typed qg.2 h
      exact ⟨(IU4103.typed raw.family fi).1,qg.1,hh.1,fun _ => bitsInsideOmega P.H P.hw hh.2⟩
    · have gf := raw.limit _ _ fi l
      have qg := IU4103.typed gf kq
      have hh := IU4103.typed qg.2 h
      exact ⟨(IU4103.typed raw.family fi).1,qg.1,hh.1,fun _ => hh.2⟩
  · have gf := raw.successor _ _ _ fi ji
    have qg := IU4103.typed gf kq
    exact ⟨(IU4103.typed raw.family fi).1,qg.1,qg.2 _ h,
      fun z => z.elim (fun z => (z _ (IU4103.succMem ji)).elim) (fun l => (l.2 ⟨_,ji⟩).elim)⟩

theorem unusable_false {P : RawPlan M} {x i k n m : M.obj} {j : N M}
    (hx : M.mem x P.X) (c : readCoord P j.v i k n m) (invalid : ¬ usable P i k n m) :
    ¬ IU4102.row P.O j.v x :=
  fun h => invalid (actual_test_typed hx ((oldRow_test P c x).mp h).2)

/-- The exact atom of a Core guard is either verified by a
physical matching certificate or automatically constant false
because its original coordinate tuple cannot be typed. -/
def PinnedTest (P : RawPlan M) (L W x : M.obj) (w j : N M) (b : Bool) : Prop :=
  TestProof P L W x w j b ∨
    (b = false ∧ ∃ i k n m, readCoord P j.v i k n m ∧ ¬ usable P i k n m)

theorem pinned_test_sound {P : RawPlan M} {L W x V y : M.obj} {w j : N M}
    (trees : AddressTrees M.omega P.a L W) (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (com : Completes P.a P.I V w)
    (move : MovedDiagram M.omega P.a L W V x y) {b : Bool}
    (proof : PinnedTest P L W x w j b) :
    IU4102.row P.O j.v y ↔ b = true := by
  rcases proof with test|⟨rfl,i,k,n,m,c,invalid⟩
  · exact test_proof_sound trees per hx hy com move test
  · exact ⟨fun h => False.elim (unusable_false hy c invalid h),fun h => Bool.noConfusion h⟩

end IU4101TypedGuardTests
