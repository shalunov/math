import IU13BNativeSectionReadTree

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge
namespace IU13B1.NativeProjection

variable {M : ZFCModel.{0}} {F d Y R H : M.obj}

theorem sectionReadTree_prefix (dt : SectionReadTree M F d Y R H) {n u p : M.obj}
    (full : M.mem (M.ordered n (M.ordered p u)) H)
    (m : M.obj) (hm : M.mem m M.omega) (sub : M.sub m n) :
    ∃ v q, BitsAt M u m v ∧ BitsAt M p m q ∧
      M.mem (M.ordered m (M.ordered q v)) H := by
  obtain ⟨n',u',p',e,hn,_,_,test⟩ := (dt _).mp full
  obtain ⟨e₁,e₂⟩ := ordered_inj (M := M) e
  obtain ⟨e₃,e₄⟩ := ordered_inj (M := M) e₂
  subst n'
  subst p'
  subst u'
  obtain ⟨v,vc⟩ := M.cut m (M.env u) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  obtain ⟨q,qc⟩ := M.cut m (M.env p) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  have vb : BitsAt M u m v :=
    ⟨fun i hi => ((vc i).mp hi).1,fun i hi => (vc i).trans (and_iff_right hi)⟩
  have qb : BitsAt M p m q :=
    ⟨fun i hi => ((qc i).mp hi).1,fun i hi => (qc i).trans (and_iff_right hi)⟩
  refine ⟨v,q,vb,qb,(dt _).mpr ⟨m,v,q,rfl,hm,vb.1,qb.1,?_⟩⟩
  intro k s j kw sm sf dj jm km
  refine (qb.2 _ jm).trans ((test _ _ _ kw sm sf dj (sub _ jm) (fun i hi => sub _ (km _ hi))).trans ⟨?_,?_⟩)
  · rintro ⟨b,f,bw,co,fy,sf,bf⟩
    exact ⟨b,f,bw,fun i hi => (vb.2 _ (km _ hi)).trans (co _ hi),fy,sf,bf⟩
  · rintro ⟨b,f,bw,co,fy,sf,bf⟩
    exact ⟨b,f,bw,fun i hi => (vb.2 _ (km _ hi)).symm.trans (co _ hi),fy,sf,bf⟩

theorem correspondingProduct_prefix {κ T C n u p g : M.obj}
    (tr : RankedTree M F d κ T) (dt : SectionReadTree M F d Y R H)
    (j : CorrespondingProduct M T H C)
    (full : M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p u))) C)
    (m : M.obj) (hm : M.mem m M.omega) (sub : M.sub m n) :
    ∃ v q h, BitsAt M u m v ∧ BitsAt M p m q ∧ M.sub h g ∧
      M.mem (M.ordered (M.ordered m (M.ordered q h)) (M.ordered m (M.ordered q v))) C := by
  obtain ⟨n',p',g',u',e,ct,st⟩ := (j _).mp full
  obtain ⟨r,s⟩ := ordered_inj (M := M) e
  have rt : M.mem (M.ordered n (M.ordered p g)) T := r.symm ▸ ct
  have rd : M.mem (M.ordered n (M.ordered p u)) H := s.symm ▸ st
  obtain ⟨v,q,vb,qb,br⟩ := sectionReadTree_prefix dt rd m hm sub
  obtain ⟨q₁,h,qs,bit,hs,bt⟩ := rankedTree_prefix tr rt m hm sub
  have eq : q = q₁ := M.laws.ext _ _ fun i =>
    ⟨fun a => (bit _ (qb.1 _ a)).mpr ((qb.2 _ (qb.1 _ a)).mp a),
      fun a => (qb.2 _ (qs _ a)).mpr ((bit _ (qs _ a)).mp a)⟩
  exact ⟨v,q,h,vb,qb,hs,(j _).mpr ⟨m,q,h,v,rfl,eq.symm ▸ bt,br⟩⟩

end IU13B1.NativeProjection
