import DyadicAE
import Statement872
import MatchSplit

/-!
When the old window can be injected into a bit and an assignment from H,
the price word absorbs the bit. The tail remains unchanged on the new
window. Both coding and recovery are statements about internal graphs.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 2500000

theorem half_price {K L T H g B F k : V} (sub : M.Sub K L) (diff : M.Diff L K T)
    (ig : M.Injects g (h.space K M.two) (h.prod M.two H))
    (sh : M.Sub H (h.space K M.two)) (sb : M.Sub B (h.space L M.two))
    (carry : ∀ b c u t, M.E b B → M.E c H → M.IsFun u L M.two → M.IsFun t T M.two →
      M.Sub t b → M.Sub t u → M.Sub c u → M.E u F)
    (cap : M.DPrice (M.succ k) F (h.space L M.two)) :
    M.DPrice k B (h.space L M.two) := by
  obtain ⟨s,fs,es⟩ := h.split_graph (X := M.two) sub diff
  obtain ⟨f,inj⟩ := h.dprice_iff.mp cap
  have parts {x y a b z} (xz : M.App s (M.op x y) z) (az : M.App s (M.op a b) z) :
      x = a ∧ y = b := by
    obtain ⟨fx,fy,fz,sx,sy⟩ := (es _ _ _).mp xz
    obtain ⟨fa,fb,_,sa,sb'⟩ := (es _ _ _).mp az
    exact ⟨h.dprice_sub_eq fx fa fz sx sa,h.dprice_sub_eq fy fb fz sy sb'⟩
  let D := h.prod (h.space k M.two) B
  let R := fun i j => ∃ p b a t d c u v,
    i = M.op p b ∧ M.App s (M.op a t) b ∧ M.App g a (M.op d c) ∧
    M.App s (M.op c t) u ∧ M.E v (h.space (M.succ k) M.two) ∧
    M.Sub p v ∧ M.App v k d ∧ M.App f (M.op v u) j
  have dec : M.FO (fun z : V × V => R z.1 z.2) := by
    unfold R Sub
    zf_form
  have tot (i) (hi : M.E i D) :
      ∃ j, M.E j (h.space L M.two) ∧ R i j ∧
        ∀ w, M.E w (h.space L M.two) → R i w → w = j := by
    obtain ⟨p,b,hp,hb,rfl⟩ := h.prod_iff.mp hi
    have fp := h.space_iff.mp hp
    have fb := h.space_iff.mp (sb _ hb)
    have st : M.Sub T L := fun _ e => ((diff _).mp e).1
    obtain ⟨a,fa,ab⟩ := h.dyadic_restrict sub fb
    obtain ⟨t,ft,tb⟩ := h.dyadic_restrict st fb
    have split := (es _ _ _).mpr ⟨fa,ft,fb,ab,tb⟩
    obtain ⟨dc,hdc,ga,_⟩ := ig.1.2 _ (h.space_iff.mpr fa)
    obtain ⟨d,c,hd,hc,rfl⟩ := h.prod_iff.mp hdc
    have fc := h.space_iff.mp (sh _ hc)
    obtain ⟨v,fv,pv,vd⟩ := h.dprice_append fp hd
    obtain ⟨u,fu,cu,tu⟩ := h.dyadic_patch sub diff fc ft
    have patch := (es _ _ _).mpr ⟨fc,ft,fu,cu,tu⟩
    have hu := carry b c u t hb hc fu ft tb tu cu
    have hv := h.space_iff.mpr fv
    obtain ⟨j,hj,fj,un⟩ := inj.1.2 _ (h.op_mem.mpr ⟨hv,hu⟩)
    refine ⟨j,hj,⟨p,b,a,t,d,c,u,v,rfl,split,ga,patch,hv,pv,vd,fj⟩,?_⟩
    rintro w _ ⟨p',b',a',t',d',c',u',v',e,split',ga',patch',hv',pv',vd',fw⟩
    obtain ⟨ep,eb⟩ := h.op_inj.mp e
    subst p' b'
    obtain ⟨ea,et⟩ := parts split split'
    subst a' t'
    obtain ⟨ed,ec⟩ := h.op_inj.mp (h.app_unique ig.1 ga ga')
    subst d' c'
    have eu := h.app_unique fs patch patch'
    have ev := h.dprice_append_eq fv (h.space_iff.mp hv') fp pv pv' vd vd'
    subst u' v'
    exact un _ fw
  obtain ⟨r,fr,er⟩ := h.function _ _ R dec tot
  refine h.dprice_iff.mpr ⟨r,fr,?_⟩
  intro i i' j ij ij'
  obtain ⟨hi,_,p,b,a,t,d,c,u,v,rfl,split,ga,patch,hv,pv,vd,fj⟩ := (er _ _).mp ij
  obtain ⟨hi',_,p',b',a',t',d',c',u',v',rfl,split',ga',patch',_,pv',vd',fj'⟩ :=
    (er _ _).mp ij'
  obtain ⟨ev,eu⟩ := h.op_inj.mp (inj.2 _ _ _ fj fj')
  subst v' u'
  obtain ⟨ec,et⟩ := parts patch patch'
  subst c' t'
  have fv := h.space_iff.mp hv
  have ed := h.app_unique fv vd vd'
  subst d'
  have ea := ig.2 _ _ _ ga ga'
  subst a'
  have fp := h.space_iff.mp (h.op_mem.mp hi).1
  have fp' := h.space_iff.mp (h.op_mem.mp hi').1
  exact h.op_inj.mpr ⟨h.dprice_sub_eq fp fp' fv pv pv',h.app_unique fs split split'⟩

end IU872.ZF.Ops.Model
