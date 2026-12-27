import GoodFactor1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G H J : GroupCode M) {s t v R i q a Q Z T C B : M.obj}

theorem good_after (hs : GroupTopology G s) (p : IU16411.Good G H s t R i q)
    (emb : TopEmbedding H J t v a) : ∃ b, IU16411.Good G J s v R i b := by
  obtain ⟨b,g,k⟩ := IU16411.compose p.1 emb.1.1
  refine ⟨b,g,?_,?_⟩
  · intro V hV x hx h
    rw [k _ hx] at h
    obtain ⟨A,hA,ax,l⟩ := emb.2.1 _ hV _ (p.1.1.2 _ hx).1 h
    obtain ⟨C,hC,cx,u⟩ := p.2.1 A hA x hx ax
    refine ⟨C,hC,cx,fun y hy => ?_⟩
    rw [k _ (hs.subsets _ hC _ hy)]
    exact l _ (u _ hy)
  intro U hu u e
  obtain ⟨B,hB,hj,r⟩ := p.2.2 _ hu u e
  obtain ⟨V,hV,hv,l⟩ := emb.2.2 _ hB _ H.unit_mem hj
  rw [emb.1.1.2.1] at hv
  refine ⟨V,hV,hv,fun y hy b => r _ hy (l _ (p.1.1.2 _ hy).1 ?_)⟩
  rw [← k _ hy]
  exact b

theorem good_quotient (hs : HausdorffSIN G s) (ab : Abelian G) (w : WeightLE G s M.K)
    (R i : M.obj) : ∃ H : GroupCode M, ∃ v q,
      MetricClass M Abelian H v ∧ IU16411.Good G H s v R i q := by
  by_cases valid : ∃ U, M.mem U s ∧ M.mem G.id U ∧ IU16411.Section M R i U
  · obtain ⟨U,hu,eu,p⟩ := valid
    obtain ⟨L,v,q,B,m,size,a,f,_,c,h,e,b⟩ := abelian_factor G hs ab w hu eu
    refine ⟨L,v,q,⟨m,size,a⟩,f,c,fun V _ _ r => ?_⟩
    obtain rfl := M.laws.ext U V (fun x => (p x).trans (r x).symm)
    exact ⟨B,h,e,b⟩
  obtain ⟨L,v,q,B,m,size,a,f,_,c,_⟩ := abelian_factor G hs ab w hs.univ G.unit_mem
  exact ⟨L,v,q,⟨m,size,a⟩,f,c,fun U hu e r => (valid ⟨U,hu,e,r⟩).elim⟩

theorem available_factor (hs : HausdorffSIN G s) (ab : Abelian G) (w : WeightLE G s M.K)
    (cp : M.CountablePower M.K) (q : Fractions M Q) (r : Roster M M.K Q Z T)
    (c : Together M M.K Q Z T C) (b : AbelianRoster M Z B) (R i : M.obj) :
    ∃ z, M.mem z B ∧ FactorChoice M G.carrier G.mul G.id s R T i z := by
  obtain ⟨H,v,f,⟨m,sz,j⟩,p⟩ := good_quotient G hs ab w R i
  obtain ⟨L,t,k,d,_,_,emb,u,h,_,a,_⟩ := realize H cp q r c b m sz
  refine ⟨_,a.mpr j,(choose_factor G L hs.toGroupTopology r.1 u).mpr ?_⟩
  rw [h]
  exact good_after G H L hs.toGroupTopology p emb

end IU1796.History
