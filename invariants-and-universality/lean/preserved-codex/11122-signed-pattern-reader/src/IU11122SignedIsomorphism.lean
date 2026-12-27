import IU11122SignedGraph

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

theorem normal_mem (h : Normalized V y) (m : V.mem q y) : Interior V q := by
  obtain ⟨o,ho,sub,_⟩ := h.2.2
  exact (ho _).mp (sub _ m)

theorem sub_gap (h : LT V.toSets x y) : ∃ q, V.mem q y ∧ ¬ V.mem q x := by
  by_contra no
  exact h.2 (V.laws.ext _ _ fun i => ⟨h.1 i,
    fun m => Classical.byContradiction fun n => no ⟨i,m,n⟩⟩)

theorem normal_gap (h : Normalized V y) : ∃ q, Interior V q ∧ ¬ V.mem q y := by
  obtain ⟨o,ho,lt⟩ := h.2.2
  obtain ⟨q,m,n⟩ := sub_gap lt
  exact ⟨q,(ho _).mp m,n⟩

theorem phi_test (cx : SignedCut V x) (ph : Phi V x y) (h : Bridge V s q) :
    V.mem q y ↔ V.mem s x := by
  constructor
  · intro m
    obtain ⟨t,mt,k⟩ := (ph _).mp m
    exact (signed_saturated cx k h).mp mt
  exact fun m => (ph _).mpr ⟨s,m,h⟩

theorem psi_test (cy : Normalized V y) (ps : Psi V y x) (h : Bridge V s q) :
    V.mem s x ↔ V.mem q y := by
  constructor
  · intro m
    obtain ⟨r,mr,k⟩ := (ps _).mp m
    exact (image_saturated cy.1 k h).mp mr
  exact fun m => (ps _).mpr ⟨q,m,h⟩

theorem phi_normalized (cx : SignedCut V x) (ph : Phi V x y) : Normalized V y := by
  obtain ⟨s,ms⟩ := cx.1
  obtain ⟨q,bq⟩ := (cx.2.2.1 _ ms).1.rise
  have mq := (phi_test cx ph bq.bridge).mpr ms
  obtain ⟨t,st,nt⟩ := cx.2.1
  obtain ⟨r,br⟩ := st.rise
  have nr := mt (phi_test cx ph br.bridge).mp nt
  have inside (a) (ma : V.mem a y) : Interior V a := by
    obtain ⟨_,_,l⟩ := (ph _).mp ma
    exact l.valid.2
  obtain ⟨o,wo⟩ := low_set (1 : N V) 1
  have ho := weight_unit N.one_pos wo
  refine ⟨⟨⟨r,br.valid.2.1,nr⟩,?_,?_⟩,nonempty_set mq,
    o,ho,fun a h => (ho a).mpr (inside a h),fun e => nr (e.symm ▸ (ho r).mpr br.valid.2)⟩
  · intro a ma
    obtain ⟨u,mu,bu⟩ := (ph _).mp ma
    obtain ⟨_,v,mv,l⟩ := cx.2.2.1 _ mu
    obtain ⟨b,bv⟩ := (cx.2.2.1 _ mv).1.rise
    exact ⟨bu.valid.2.1,b,(ph _).mpr ⟨v,mv,bv.bridge⟩,(bridge_order bu bv.bridge).mp l⟩
  intro a b pa mb lt
  have ia : Interior V a := ⟨pa,rate_trans pa (inside b mb).1 (positive N.one_pos N.one_pos)
    lt (inside b mb).2⟩
  obtain ⟨u,bu⟩ := inverse_ratio ia
  obtain ⟨v,mv,bv⟩ := (ph _).mp mb
  exact (ph _).mpr ⟨u,cx.2.2.2 u v bu.valid.1 mv ((bridge_order bu bv).mpr lt),bu⟩

theorem psi_signed (cy : Normalized V y) (ps : Psi V y x) : SignedCut V x := by
  obtain ⟨q,mq⟩ : ∃ q, V.mem q y := by
    by_contra no
    exact cy.2.1 (V.laws.ext _ _ fun q =>
      iff_of_false (fun m => no ⟨q,m⟩) (V.laws.empty_spec _))
  obtain ⟨s,bs⟩ := inverse_ratio (normal_mem cy mq)
  obtain ⟨r,ir,nr⟩ := normal_gap cy
  obtain ⟨t,bt⟩ := inverse_ratio ir
  refine ⟨⟨s,(ps _).mpr ⟨_,mq,bs⟩⟩,⟨t,bt.valid.1,mt (psi_test cy ps bt).mp nr⟩,?_,?_⟩
  · intro a ma
    obtain ⟨u,mu,bu⟩ := (ps _).mp ma
    obtain ⟨_,v,mv,l⟩ := cy.1.2.1 _ mu
    obtain ⟨b,bv⟩ := inverse_ratio (normal_mem cy mv)
    exact ⟨bu.valid.1,b,(ps _).mpr ⟨v,mv,bv⟩,(bridge_order bu bv).mpr l⟩
  intro a b sa mb lt
  obtain ⟨u,bu⟩ := sa.rise
  obtain ⟨v,mv,bv⟩ := (ps _).mp mb
  exact (ps _).mpr ⟨u,cy.1.2.2 _ v bu.valid.2.1 mv
    ((bridge_order bu.bridge bv).mp lt),bu.bridge⟩

theorem psi_phi (cx : SignedCut V x) (ph : Phi V x y) : Psi V y x := by
  intro s
  constructor
  · intro m
    obtain ⟨q,h⟩ := (cx.2.2.1 _ m).1.rise
    exact ⟨q,(phi_test cx ph h.bridge).mpr m,h.bridge⟩
  exact fun ⟨_,m,h⟩ => (phi_test cx ph h).mp m

theorem phi_psi (cy : Normalized V y) (ps : Psi V y x) : Phi V x y := by
  intro q
  constructor
  · intro m
    obtain ⟨s,h⟩ := inverse_ratio (normal_mem cy m)
    exact ⟨s,(psi_test cy ps h).mpr m,h⟩
  exact fun ⟨_,m,h⟩ => (psi_test cy ps h).mp m

theorem psi_unique (h : Psi V y x) (k : Psi V y z) : x = z :=
  V.laws.ext _ _ fun s => (h s).trans (k s).symm

theorem phi_unique (h : Phi V x y) (k : Phi V x z) : y = z :=
  V.laws.ext _ _ fun q => (h q).trans (k q).symm

theorem phi_sub (cx : SignedCut V x) (cu : SignedCut V u)
    (ph : Phi V x y) (pk : Phi V u v) :
    V.sub x u ↔ V.sub y v := by
  constructor
  · intro sub q m
    obtain ⟨s,ms,b⟩ := (ph q).mp m
    exact (pk q).mpr ⟨s,sub _ ms,b⟩
  intro sub s m
  obtain ⟨q,mq,b⟩ := (psi_phi cx ph s).mp m
  exact (psi_phi cu pk s).mpr ⟨q,sub _ mq,b⟩

theorem phi_lt (cx : SignedCut V x) (cu : SignedCut V u)
    (ph : Phi V x y) (pk : Phi V u v) :
    LT V.toSets x u ↔ LT V.toSets y v := by
  refine and_congr (phi_sub cx cu ph pk) (not_congr ⟨fun e => ?_,fun e => ?_⟩)
  · subst u
    exact phi_unique ph pk
  subst v
  exact psi_unique (psi_phi cx ph) (psi_phi cu pk)

end
end IU11122
