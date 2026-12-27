import ReadSafe

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

def Candidate (K F u B n m r x y c : V) :=
  ∃ l t, M.App B c (M.op (M.succ n) (M.op l t)) ∧ Refines h I n m r l t ∧
    Safe h I K F u (M.succ n) l t ∧ ∃ z, M.E z (h.space I D) ∧ Hybrid M (M.succ n) x y z ∧
      A.Reach K (M.succ n) l t z

theorem candidate_family (K F u B n m r x : V) :
    M.Family (h.space I D) M.N (fun y c => A.Candidate K F u B n m r x y.val c.val) :=
  prob_family (A.Candidate K F u B n m r x)
    (by unfold Candidate Refines Safe Rejects RowBits Reach Band Hybrid CoinDraw Read Same Sub Enc; zf_form)

structure Fusion (K F G x u B : V) : Prop where
  rd : A.Readback G K F
  ser : A.Serial x B
  hu : M.E u h.tape
  stays : ∀ n, M.E n M.N → A.Persists K n x
  leaves : ∀ n, M.E n M.N → A.Prob (fun y => ∀ z, M.E z (h.space I D) →
    Hybrid M n x y.val z → ∀ v, M.App G z v → ¬ M.E u v)

theorem candidates (x : X) (f : A.Fusion K F G x.val u B)
    (hn : M.E n M.N) (hm : M.E m M.N) (hr : M.E r h.tape) (low : A.Low n r x.val)
    (win : A.High K n n m r x) (s : Safe h I K F u n m r) :
    A.Prob (fun y => ∃ c : M.El M.N, A.Candidate K F u B n m r x.val y.val c.val) := by
  have hs := h.ind.2 _ hn
  have keep := (A.high_code _ _ _ _ _ x).mp
    (f.stays _ hn _ _ hm hr low ((A.high_code _ _ _ _ _ x).mpr win))
  apply h.row_ae_mono (h.ae_meet A.subset keep (f.leaves _ hs))
  rintro y ⟨⟨t,tk,b,ty⟩,away⟩
  let z := h.hybrid (M.succ n) x (A.draws.eval y)
  obtain ⟨v,_,zv,_⟩ := f.rd.fg.2 _ z.property
  have miss := away z.val z.property (h.hybrid_spec _ _ _) v zv
  obtain ⟨l,hl,d,a⟩ := A.safe_step f.rd tk ty zv miss f.hu hn hm s b
  obtain ⟨c,hc,e⟩ := f.ser.1 _ _ t hs hl (f.rd.closed.1 _ tk)
    ⟨z.val,ty,frozen_same _ x (A.draws.eval y)⟩
  exact ⟨⟨c,hc⟩,l,t,e,d,a,z.val,z.property,h.hybrid_spec _ _ _,t,tk,band_refl,ty⟩

theorem candidate_high (x : X) (ser : A.Serial x.val B)
    (all : A.Prob (fun y => A.Candidate K F u B n m r x.val y.val c))
    (e : M.App B c (M.op (M.succ n) (M.op l t))) : A.High K (M.succ n) (M.succ n) l t x := by
  apply h.row_ae_mono all
  rintro y ⟨l',t',e',_,_,z,hz,hy,a,b,g,u'⟩
  obtain ⟨_,rfl,d⟩ := ser.2.2 _ _ _ _ _ _ _ e e'
  have eq := (h.hybrid_eq _ x (A.draws.eval y) ⟨z,hz⟩).mp hy
  exact ⟨a,b,band_trans d g,Eq.mp (congrArg (fun z : X => A.CoinDraw a z.val) eq) u'⟩

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t n m r l c u B H W Y Z : V}
local notation "X" => z.ops.El (z.model.space I D)

open Ops.Model.ArrayData

theorem count_pick (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    {p : X → z.ops.El z.ops.N → Prop} (fam : z.ops.Family (z.model.space I D) z.ops.N p)
    (full : A.Prob fun y => ∃ c, p y c) : ∃ c, A.Prob fun y => p y c := by
  apply Classical.byContradiction
  intro no
  have neg : z.ops.Family (z.model.space I D) z.ops.N (fun y c => ¬ p y c) := by
    obtain ⟨R,e⟩ := fam
    obtain ⟨H,_,a⟩ := z.model.graph (z.model.space I D) z.ops.N
      (fun y c => ¬ z.ops.App R y c) (by zf_form)
    exact ⟨H,fun y c => (a _ _).trans ((and_iff_right y.property).trans
      ((and_iff_right c.property).trans (not_congr (e y c))))⟩
  have all := z.row_count d A neg (fun c =>
    ((z.row_trace d A).decide _ (z.model.test_section fam c)).resolve_left fun a => no ⟨c,a⟩)
  obtain ⟨_,⟨c,a⟩,b⟩ := z.model.fiber_point (z.model.ae_meet A.subset full all)
  exact b c a

theorem fusion_step (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (x : X) (f : A.Fusion K F G x.val u B)
    (hn : E n z.ops.N) (hm : E m z.ops.N) (hr : E r z.model.tape) (low : A.Low n r x.val)
    (win : A.High K n n m r x) (s : Safe z.model I K F u n m r) :
    ∃ c l t, z.ops.App B c (z.ops.op (z.ops.succ n) (z.ops.op l t)) ∧
      Refines z.model I n m r l t ∧ Safe z.model I K F u (z.ops.succ n) l t ∧
      A.High K (z.ops.succ n) (z.ops.succ n) l t x := by
  obtain ⟨c,full⟩ := z.count_pick d A (A.candidate_family K F u B n m r x.val)
    (A.candidates x f hn hm hr low win s)
  obtain ⟨_,l,t,e,g,a,_⟩ := z.model.fiber_point full
  exact ⟨_,l,t,e,g,a,A.candidate_high x f.ser full e⟩

end ZFAD
end
end IU872.ZF

