import WordImages1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G D : GroupCode M) {W Z Y t d : M.obj}

theorem PowerAlgebra.evaluation (h : PowerAlgebra G D W) (hy : M.mem Y W) :
    ∃ f, Hom D G f ∧
      (∀ z, M.mem z D.carrier → M.app f (D.inverse z) = G.inverse (M.app f z)) ∧
      ∀ z, M.mem z D.carrier → M.app f z = M.app z Y := by
  obtain ⟨R,r⟩ := M.relate D.carrier G.carrier (M.env Y)
    (fun s => M.atPair (s 0) (s 2) (s 1)) (by sets16410)
  change M.Rel D.carrier G.carrier R (fun z u => M.atPair z Y u) at r
  obtain ⟨f,m,p⟩ := ZFCModel.select r (fun _ hz => ⟨_,(h.map _ hz).2 _ hy⟩)
  have e (z) (hz : M.mem z D.carrier) := (map_at (h.map _ hz) (p z hz)).symm
  refine ⟨f,⟨m,(e _ D.unit_mem).trans (h.unit _ hy),?_⟩,?_,e⟩
  · intro x y hx hy'
    rw [e _ (product_mem D hx hy'),e _ hx,e _ hy',h.mul _ _ hx hy' _ hy]
  · intro x hx
    rw [e _ (inverse_mem D hx),e _ hx,h.inv _ hx _ hy]

theorem PowerAlgebra.words (h : PowerAlgebra G D W) (a : Satisfies G Z) :
    Satisfies D Z := by
  intro n v s p hn hv hs b l x mb ml t val
  have hx : M.mem x D.carrier := by
    obtain ⟨_,u,y⟩ := val
    exact (pair_domain u.map y).2
  apply map_unique (h.map _ hx) (h.map _ D.unit_mem)
  intro Y hy
  obtain ⟨f,j,i,e⟩ := h.evaluation G D hy
  obtain ⟨A,m,k⟩ := post mb j.1
  obtain ⟨L,hL,letG,q⟩ := push_word D G j i hn hv mb ml t val m k
  rw [← e _ hx,h.unit _ hy]
  exact a n v s p hn hv hs A L _ m hL letG q

theorem PowerAlgebra.abelian (h : PowerAlgebra G D W) (a : Abelian G) :
    Abelian D := by
  intro x y hx hy
  apply map_unique (h.map _ (product_mem D hx hy)) (h.map _ (product_mem D hy hx))
  intro Y v
  rw [h.mul _ _ hx hy _ v,h.mul _ _ hy hx _ v]
  exact a _ _ ((h.map _ hx).2 _ v).1 ((h.map _ hy).2 _ v).1

/-- Compression is simultaneous for all internally small topological
    subgroups. It preserves every signed identity true in the product. -/
theorem compress (gch : M.GCH) (a : LeftGauge G t d) :
    ∃ E : GroupCode M, ∃ v e, M.AtMost E.carrier M.K ∧ LeftGauge E v e ∧
      Metrizable E v ∧ WeightLE E v M.K ∧ (Abelian G → Abelian E) ∧
      (∀ Z, Satisfies G Z → Satisfies E Z) ∧
      ∀ (J : GroupCode M) s, GroupTopology J s → M.AtMost J.carrier M.K →
        Receives J G s t → Receives J E s v := by
  obtain ⟨V,B,F,N,W,U,g⟩ := group_witness G gch d
  obtain ⟨H,h⟩ := frame_model g.witness g.histories.small.le g.histories.bound
  obtain ⟨A,p,small,axis,b⟩ := regular_carrier G a g h
  obtain ⟨D,rfl,u⟩ := p.group G
  have ultra := g.witness.ultra
  obtain ⟨l,m⟩ := limit_tests G D u ultra d
  have pre := limit_pre G D u ultra a b m
  obtain ⟨E,f,j⟩ := separated_group D pre
  obtain ⟨c,lo⟩ := smaller_radius (twoRadius M)
  obtain ⟨v,e,q,cut⟩ := quotient_gauge D E pre j lo
  have size := ZFCModel.trans (sub_bound j.reps.sub) small
  refine ⟨E,v,e,size,q,metrizable_gauge E q,weight_small E M.laws.K_spec.1 q size,
    fun ab => j.abelian D E (u.abelian G D ab),
    fun _ w => j.words D E (u.words G D w),?_⟩
  rintro J s top sz ⟨k,emb⟩
  obtain ⟨x,row⟩ := row_lift G D g u axis sz emb.1.1.1
  exact guest_transfer G D E J a u ultra m j cut q top emb row

end IU1796.History
