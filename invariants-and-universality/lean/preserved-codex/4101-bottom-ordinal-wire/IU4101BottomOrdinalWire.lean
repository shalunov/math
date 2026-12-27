import IU4101UpperOnlyPlacement
import IU4101BottomRecords
import IU4101LimitRungClasses

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine IU4101RawPayload
open IU4101LimitSlotBorel IU4101LimitRungClasses IU4101UniformRankEquations IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101BottomOrdinalWire
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

theorem no_mark_at_zero {P : RawPlan M} {r w : N M}
    (zr : IU4102.void (rank P.I r)) (a : Legal P r w) :
    lo w = 1 ∧ origin w = r ∧ pathValue w = pathValue (single r) := by
  have last : pred (lo w) = 0 := by
    rcases casesN (pred (lo w)) with e|⟨j,jh⟩
    · exact e
    · have step := a.next j (jh ▸ last_lt a.nonempty)
      have e := step_below step
      rw [←jh] at e
      change M.mem (rank P.I (look w j)) (rank P.I (head w)) at e
      rw [a.ends] at e
      exact (zr _ e).elim
  have len : lo w = 1 := (last_succ a.nonempty).symm.trans (congrArg S last)
  have orig : origin w = r := by
    have h := a.ends
    rwa [head,last] at h
  have nw := numeric_word_spec w
  have ns := numeric_word_spec (single r)
  have nl : (lo w).v = (lo (single r)).v := congrArg N.v (len.trans (single_len r).symm)
  have eq : numericWord w = numericWord (single r) := by
    apply IU311Internal.On.ext nw.1
      (show IU311Internal.On M (lo w).v (numericWord (single r)) from nl.symm ▸ ns.1)
    intro j hj
    let k : N M := ⟨j,IU311Internal.bounded_nat (lo w) j hj⟩
    have h1 : k < lo w := hj
    have h2 : k < S 0 := by rw [len] at h1; exact h1
    have ko : k = 0 := (ltS.mp h2).elim id (fun h => (lt0 _ h).elim)
    have w1 : read M (numericWord w) j = (look w k).v := nw.2 k h1
    have ss : k < lo (single r) := (single_len r).symm ▸ h2
    have w2 : read M (numericWord (single r)) j = (look (single r) k).v := ns.2 k ss
    rw [w1,w2,ko,single_read]
    exact congrArg N.v orig
  exact ⟨len,orig,by rw [pathValue,pathValue,nl,eq]⟩

def bottomIndex (P : RawPlan M) (r a : N M) := hi (normName P r a)

theorem bottom_index_code (P : RawPlan M) {r a : Γ → N M} (dr : Num A r) (da : Num A a) :
    Num A (fun x => bottomIndex P (r x) (a x)) :=
  (norm_name_code P dr da).hi

/-- The ordinal digit name has a unique genuine bottom genealogy.
Its exposed root digit is exactly the input to the existing
bottom dummy/real payload reader. -/
theorem bottom_name_shape {P : RawPlan M} {B C E D : M.obj} {r a : N M}
    (ar : active P r) (zr : IU4102.void (rank P.I r)) :
    symbolAt P B C E D r a =
      M.ordered (pathValue (single r)) (leafValue P B C E D (single r) (bottomIndex P r a)) := by
  have en := no_mark_at_zero zr (normalized_legal ar a)
  unfold symbolAt fromName bottomIndex
  rw [en.2.2]
  unfold leafValue
  rw [en.2.1,show origin (single r) = r from single_read r]

theorem zero_evaluated_actual {P : RawPlan M} {L C E Q W T A G K M' B F' R Y p D z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' R Y p P.O)
    (dx : M.mem D P.X) (za : M.mem z P.a) (zz : IU4102.void z) (i : N M) :
    evaluated B z D i = rawPath z D i := by
  let bank := diagram.toFixedBank
  obtain ⟨J,dJ⟩ := IU4103.total bank.family dx
  have ev := ((bank.eval _ _).mp dJ).2
  obtain ⟨f,zf⟩ := IU4103.total ev.1 za
  obtain ⟨S,_,_,st⟩ := ev.2 _ _ za zf
  have raw : IU4102.val D z f := by
    rcases st with ⟨eq,_⟩|⟨_,(⟨_,h⟩|⟨j,sj,_⟩|⟨lm,_⟩)⟩
    · exact (IU4101.irref P.H _ (eq ▸ za)).elim
    · exact h
    · exact (zz _ (IU4103.succMem sj)).elim
    · exact (lm.1 zz).elim
  unfold evaluated rawPath
  rw [read_old bank.family dJ,read_old ev.1 zf,
    read_old ((P.raw _).mp dx).family raw]

end IU4101BottomOrdinalWire
