import SignedRecord1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {Z S a P : M.obj}

def CompleteRecord (s : ScalarSystem M) (S P a z : M.obj) :=
  ∃ H : GroupCode M, ∃ ρ τ d, z = recordAt H τ d ∧
    Accepted H s.Q s.R s.f s.g s.w P a ρ d ∧ CutComplete H d ∧
    SignedAction H s.Q s.R S ρ τ

theorem signed_roster (q : Fractions M s.Q) (sig : SignedLine M s.Q s.R S)
    (r : Records M s.Q s.R s.f s.g s.w P a Z) :
    ∃ Y, M.AtMost Y Z ∧ ∀ y, M.mem y Y ↔ CompleteRecord s S P a y := by
  obtain ⟨B,sub,k⟩ := closed_subset M Z s.Q
  let env := push M.empty (push M.one (push s.Q (push s.R (M.env S))))
  obtain ⟨Y,b,j⟩ := count_image B env
    (fun w => SignRecord M (w 2) (w 3) (w 4) (w 5) (w 6) (w 1) (w 0))
    (by apply dSignRecord) (by apply dSignRecord) (by
      intro z hz
      obtain ⟨H,σ,d,rfl,n⟩ := (r _).mp (sub _ hz)
      have h := n.2.1.action
      obtain ⟨τ,t⟩ := signed_action H sig h
      refine ⟨_,(sign_record H sig h).mpr ⟨τ,rfl,t⟩,fun y l => ?_⟩
      obtain ⟨θ,rfl,u⟩ := (sign_record H sig h).mp l
      rw [signed_unique H sig u t]
      rfl)
  refine ⟨Y,ZFCModel.trans b (sub_bound sub),fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨z,hz,w⟩ := (j y).mp hy
    obtain ⟨H,σ,d,rfl,n⟩ := (r _).mp (sub _ hz)
    obtain ⟨τ,rfl,t⟩ := (sign_record H sig n.2.1.action).mp w
    exact ⟨H,σ,τ,d,rfl,n,(closed_record H q n.2.1.norm).mp ((k _ (sub _ hz)).mp hz),t⟩
  rintro ⟨H,σ,τ,d,rfl,n,u,t⟩
  have hz := (r.read H).mpr n
  exact (j _).mpr ⟨_,(k _ hz).mpr ((closed_record H q n.2.1.norm).mpr u),
    (sign_record H sig n.2.1.action).mpr ⟨_,rfl,t⟩⟩

end IU1796.History
