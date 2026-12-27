import MatchForced
import MatchFreeze
import MatchApprox
import MatchEmpty

/-! What a failure of the printed conclusion would have to witness. -/
namespace IU872.ZF
universe u
variable {V : Type u}
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {J D q b : V} (B : h.ArrayData D q J b)

/-- Failure of the one-coordinate form of the strict-majority bound. -/
def ExceptionalLower (L : V) :=
  ∃ k v β c, M.E k J ∧ M.App b k v ∧ M.App q v β ∧ M.E c D ∧
    ¬ M.App L c β ∧ ¬ B.Prob (fun y => ∀ w, M.App y.val k w → ¬ M.App L c w)

/-- A single precision at which no internal window classifier works. -/
def ApproxFailure :=
  ∃ X k, M.Sub X (h.space J D) ∧ M.E k M.N ∧ ¬ B.WindowTest X k

theorem decide_or_failure {L : V} (d : h.Degrees D q L) :
    B.ZeroOne ∨ B.ApproxFailure := by
  by_cases bad : B.ApproxFailure
  · exact .inr bad
  left
  exact (B.zeroOne_iff_window d).mpr fun X sx k hk =>
    Classical.byContradiction fun no => bad ⟨X,k,sx,hk,no⟩

end Ops.Model.ArrayData

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {D q L I a J b S U T f K : V}
set_option maxHeartbeats 2500000

/-- Overlap or an incorrect parameter inequality produces an actual
single-coordinate exception. No product regularity premise is used. -/
theorem match_obstruction (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) (B : z.model.ArrayData D q J b)
    (u : z.ops.Ultra S U)
    (t : z.model.Tensor S (z.model.space I D) U A.law T)
    (ff : z.ops.IsFun f (z.model.prod S (z.model.space I D)) (z.model.space J D))
    (pf : z.ops.Push (z.model.prod S (z.model.space I D)) (z.model.space J D) T f B.law)
    (sk : z.ops.Sub K (z.model.prod I J)) (recK : A.Recorded J S U L f K) :
    (z.ops.DisjointRows K ∧
      ∀ i j r v, z.ops.App K i j → z.ops.App a i r → z.ops.App b j v → z.model.TuringLe r v)
    ∨ B.ExceptionalLower L := by
  by_cases ex : B.ExceptionalLower L
  · exact .inr ex
  have avoid (k v β) (hk : R k J) (bk : z.ops.App b k v) (qv : z.ops.App q v β)
      (c) (hc : R c D) (outside : ¬ z.ops.App L c β) :
      B.Prob (fun y => ∀ w, z.ops.App y.val k w → ¬ z.ops.App L c w) :=
    Classical.byContradiction fun no => ex ⟨k,v,β,c,hk,bk,qv,hc,outside,no⟩
  left
  constructor
  · intro i j k ij ik
    obtain ⟨hi,hj⟩ := z.model.op_mem.mp (sk _ ij)
    have hk := (z.model.op_mem.mp (sk _ ik)).2
    obtain ⟨v,hv,bk,_⟩ := B.param.2 _ hk
    obtain ⟨r,hr,ar,_⟩ := A.param.2 _ hi
    obtain ⟨α,_,qr,_⟩ := d.cover.1.2 _ hr
    obtain ⟨β,_,qv,_⟩ := d.cover.1.2 _ hv
    have lower := z.forced_lower d A B u t ff pf recK hi ar qr qv
    apply Classical.byContradiction
    intro ne
    apply z.match_freeze d B hj hk ne (avoid _ _ _ hk bk qv)
    intro l hl
    obtain ⟨O,co,ok⟩ := lower l hl
    refine ⟨O,co,fun x => (ok x).imp_left ?_⟩
    rintro ⟨c,hc,_,outside,low⟩
    exact ⟨c,hc,outside,low _ hj ij,low _ hk ik⟩
  · intro i j r v ij ar bv
    obtain ⟨hi,hj⟩ := z.model.op_mem.mp (sk _ ij)
    obtain ⟨α,hα,qr,_⟩ := d.cover.1.2 _ (z.model.app_mem A.param ar).2
    obtain ⟨β,_,qv,_⟩ := d.cover.1.2 _ (z.model.app_mem B.param bv).2
    have lower := z.forced_lower d A B u t ff pf recK hi ar qr qv
    apply Classical.byContradiction
    intro no
    have negate := avoid _ _ _ hj bv qv α hα (fun e => no ((d.order _ _ _ _ qr qv).mp e))
    obtain ⟨O,co,ok⟩ := z.model.ae_meet B.subset lower negate _ (z.model.ind.2 _ z.model.ind.1)
    apply z.model.full_too_large J _ O _ co.2
    intro x hx
    refine (ok ⟨x,hx⟩).resolve_left ?_
    rintro ⟨⟨c,hc,ac,_,low⟩,nav⟩
    obtain ⟨m,_,mc⟩ := d.cover.2 _ hc
    have fy := z.model.space_iff.mp (B.draws.eval ⟨x,hx⟩).property
    obtain ⟨w,hw,yw,_⟩ := fy.2 _ hj
    obtain ⟨s,_,sw⟩ := d.cover.2 _ hw
    exact nav w yw ((d.order _ _ _ _ qr sw).mpr (z.model.turing_trans
      ((d.order _ _ _ _ qr mc).mp ac) ((d.order _ _ _ _ mc sw).mp (low j hj ij w yw))))

end ZFAD
end IU872.ZF
