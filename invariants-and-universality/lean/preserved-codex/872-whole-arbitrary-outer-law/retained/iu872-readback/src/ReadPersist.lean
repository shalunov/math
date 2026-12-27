import ReadHigh

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

theorem prob_family (p : V → V → Prop) (fo : M.FO (fun a : V × V => p a.1 a.2)) :
    M.Family (h.space I D) M.N (fun x n => p x.val n.val) := by
  obtain ⟨B,_,eb⟩ := h.graph (h.space I D) M.N p fo
  exact ⟨B,fun x n => (eb _ _).trans ((and_iff_right x.property).trans (and_iff_right n.property))⟩

theorem low_change {y : V} (e : A.Low n r x) (s : M.Same n x y) : A.Low n r y := by
  obtain ⟨_,d,a⟩ := e
  exact ⟨_,d,same_join (same_flip s) a⟩

def FollowTest (K n B x y c : V) :=
  ∀ m r, M.App B c (M.op n (M.op m r)) → A.HighCode K n n m r x →
    ∀ u, M.E u (h.space I D) → Hybrid M n x y u → A.HighCode K (M.succ n) n m r u

theorem follow_family (K n B x : V) :
    M.Family (h.space I D) M.N (fun y c => A.FollowTest K n B x y.val c.val) :=
  prob_family (A.FollowTest K n B x) (by unfold FollowTest HighCode Hybrid Reach Band Same CoinDraw Read Enc; zf_form)

theorem persists_family (K : V) :
    M.Family (h.space I D) M.N (fun x n => A.Persists K n.val x.val) :=
  prob_family (fun x n => A.Persists K n x)
    (by unfold Persists Low HighCode Hybrid Reach Band Same CoinDraw Read Enc; zf_form)

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t n m r l c B H W Y Z : V}
local notation "X" => z.ops.El (z.model.space I D)

open Ops.Model Ops.Model.ArrayData

theorem persist_point (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (K n : V) (hn : E n z.ops.N) (x : X) :
    A.Prob fun y => A.Persists K n (z.model.hybrid n x y).val := by
  let h := z.model
  let M := z.ops
  obtain ⟨Z,ro⟩ := z.row_roster d A x
  obtain ⟨B,ser⟩ := A.serialize ro
  have each (c : M.El M.N) : A.Prob (fun y => A.FollowTest K n B x.val y.val c.val) := by
    by_cases ex : ∃ m r, M.App B c.val (M.op n (M.op m r)) ∧ A.High K n n m r x
    · obtain ⟨m,r,e,a⟩ := ex
      apply h.row_ae_mono (z.high_next d A x a)
      intro y good l t f _ u hu hy
      obtain ⟨_,rfl,band⟩ := ser.2.2 _ _ _ _ _ _ _ e f
      let u' : X := ⟨u,hu⟩
      apply (A.high_code _ _ _ _ _ u').mpr
      have eq : u' = h.hybrid n x (A.draws.eval y) := (h.hybrid_eq _ _ _ _).mp hy
      rw [eq]
      exact A.high_congr _ _ (fun _ _ _ => Iff.rfl) band good
    apply h.row_ae_mono (z.row_trace d A).unit
    intro _ _ m r e a
    exact (ex ⟨m,r,e,(A.high_code _ _ _ _ _ x).mp a⟩).elim
  apply h.row_ae_mono (z.row_count d A (A.follow_family K n B x.val) each)
  intro y all m r hm hr low high
  let t := h.hybrid n x (A.draws.eval y)
  have s := same_flip (frozen_same n x (A.draws.eval y))
  obtain ⟨c,hc,e⟩ := ser.1 n m r hn hm hr (A.low_change low s)
  have a := A.high_congr t x s (band_refl (m:=m) (r:=r))
    ((A.high_code _ _ _ _ _ t).mp high)
  exact all ⟨c,hc⟩ m r e ((A.high_code _ _ _ _ _ x).mpr a) t.val t.property (h.hybrid_spec _ _ _)

theorem persist_all (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a) (K : V) :
    A.Prob fun x => ∀ n : z.ops.El z.ops.N, A.Persists K n.val x.val := by
  apply z.row_count d A (A.persists_family K)
  intro n
  apply (z.mix_nat d A n.val (A.persist_internal K n.val)).mpr
  exact z.model.row_ae_mono (z.row_trace d A).unit (fun _ _ =>
    z.persist_point d A K n.val n.property _)

end ZFAD
end
end IU872.ZF

