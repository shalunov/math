import ReadConverge

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

theorem fusion_contra (d : h.Degrees D q L) (x : X)
    (f : A.Fusion K F G x.val u B) (ch : A.Chain K F u B x.val w)
    (gv : M.App G x.val v) (uv : M.E u v) : False := by
  obtain ⟨t,tk,endpt⟩ := A.chain_limit x f ch
  obtain ⟨y,hy,ty,_⟩ := A.coin_draw t (f.rd.closed.1 _ tk)
  have eq : x.val = y := by
    apply h.fun_ext (h.space_iff.mp x.property) (h.space_iff.mp hy)
    intro i hi a ia
    obtain ⟨c,_,wc,_⟩ := ch.fw.2 _ (h.ind.2 _ (A.subset _ hi))
    obtain ⟨m,r,b,_⟩ := ch.stamps _ _ wc
    obtain ⟨z,rz,s⟩ := (f.ser.2.1 _ _ _ _ b).2.2.2.2
    exact (A.band_draw d (endpt _ _ _ _ wc b) rz ty i h.ord_next a).mp
      ((s _ h.ord_next _).mp ia)
  subst y
  obtain ⟨p,_,tp,_⟩ := f.rd.ff.2 _ tk
  obtain ⟨z,fz,rz,exactly⟩ := f.rd.lists t p x.val v tp ty gv
  obtain ⟨i,iu⟩ := (exactly u).mp uv
  have hi := (h.app_mem fz iu).1
  obtain ⟨c,_,wc,_⟩ := ch.fw.2 _ (h.ind.2 _ hi)
  obtain ⟨m,r,b,safe,_⟩ := ch.stamps _ _ wc
  obtain ⟨p',tp',no⟩ := safe _ tk (endpt _ _ _ _ wc b) i h.ord_next
  obtain rfl := h.app_unique f.rd.ff tp tp'
  exact no (rz i hi u iu)

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t n m r l c B H W Y Z : V}
local notation "X" => z.ops.El (z.model.space I D)

open Ops.Model.ArrayData

theorem no_collision_impossible (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) : ¬ A.NoCollision := by
  rintro ⟨G,fg,both⟩
  let h := z.model
  let M := z.ops
  obtain ⟨K,F,rd,_⟩ := z.local_readback d A fg
    (h.intro_test _ (fun y => y = y) (by zf_form) (fun _ => iff_true_intro rfl)) (z.row_trace d A).unit
  obtain ⟨r,stays,away⟩ := h.fiber_point (h.ae_meet A.subset (z.persist_all d A K) both)
  let x := A.draws.eval r
  obtain ⟨Z,ro⟩ := z.row_roster d A x
  obtain ⟨B,ser⟩ := A.serialize ro
  obtain ⟨v,hv,xv,_⟩ := fg.2 _ x.property
  obtain ⟨u,hu,qu⟩ := d.cover.2 _ hv
  have uv := (((d.classes _ _).mp qu).2 u).mpr ⟨hu,(d.kernel _ _ _ _ qu qu).mp rfl⟩
  have f : A.Fusion K F G x.val u B := by
    refine ⟨rd,ser,hu,fun _ hn => stays ⟨_,hn⟩,?_⟩
    intro n hn
    apply h.row_ae_mono away
    intro y e t ht hy w tw uw
    obtain ⟨p,_,pw⟩ := d.cover.2 _ (h.app_mem fg tw).2
    have eq := (d.kernel _ _ _ _ pw qu).mpr ((((d.classes _ _).mp pw).2 u).mp uw).2
    subst w
    have a := (h.hybrid_eq n x (A.draws.eval y) ⟨t,ht⟩).mp hy
    exact e ⟨n,hn⟩ v xv (Eq.mp (congrArg (fun s : X => M.App G s.val v) a) tw)
  obtain ⟨w,ch⟩ := z.fusion_chain d A x f
  exact A.fusion_contra d x f ch xv uv

theorem no_head_impossible (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a) :
    ¬ A.NoHead :=
  fun e => z.no_collision_impossible d A (z.row_no_collision d A e)

end ZFAD
end
end IU872.ZF

