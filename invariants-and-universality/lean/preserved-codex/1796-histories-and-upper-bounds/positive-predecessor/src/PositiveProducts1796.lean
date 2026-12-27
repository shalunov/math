import ProductSize1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

theorem weight_small {d : M.obj} (hk : M.InfiniteCard k) (a : LeftGauge G t d)
    (size : M.AtMost G.carrier k) : WeightLE G t k := by
  obtain ⟨Q,h,count⟩ := fractions M
  obtain ⟨P,p⟩ := M.cartesian G.carrier Q
  obtain ⟨F,m,c⟩ := all_balls G a h p
  obtain ⟨j,mj,inj⟩ := prod_size hk p size (ZFCModel.trans count (omega_le hk))
  obtain ⟨R,r⟩ := M.relate G.carrier k (push j (M.env F))
    (fun s => ∃ z V, M.atPair (s 2) z (s 1) ∧ M.atPair (s 3) z V ∧ M.mem (s 0) V)
    (by sets16410)
  change M.Rel G.carrier k R (fun y i => ∃ z V, M.atPair j z i ∧ M.atPair F z V ∧ M.mem y V) at r
  refine ⟨R,fun U hu x hx xu => ?_⟩
  obtain ⟨q,b⟩ := a.basis _ hx _ hu xu
  have z := prod_hit p hx (h.has q)
  obtain ⟨hi,zi⟩ := mj.2 _ z
  obtain ⟨hv,zv⟩ := m.2 _ z
  refine ⟨_,_,hi,hv,(c _ hx q _).mpr ⟨hx,a.diag _ hx q⟩,?_,fun y => ⟨?_,?_⟩⟩
  · intro y yv
    obtain ⟨hy,e⟩ := (c _ hx q y).mp yv
    exact b _ hy e
  · intro yv
    exact (r.2 _ _ (a.top.subsets _ hv _ yv) hi).mpr ⟨_,_,zi,zv,yv⟩
  · intro hit
    obtain ⟨_,_,w,V,jw,fv,yv⟩ := (domain_rel r _ _).mp hit
    have eq := inj _ _ (pair_domain mj jw).1 z (map_at mj jw)
    rw [eq] at fv
    exact (map_at m fv).symm ▸ yv

/-- Transfer a whole eligible guest through its ordinal copy and then
    through a single coordinate of the actual internal product. -/
theorem receive_product {Q Z T C B Y s r : M.obj}
    {J : GroupCode M} (a : GroupTopology G t) (g : Realized G t k Q Z T C B)
    (p : ProductModel J k Y s r)
    (use : ∀ (H : GroupCode M) d, M.mem (diagram H d) Z →
      (M.mem (diagram H d) B ↔ Abelian G) →
      (∀ W V, WordSystem M W → LawRoster M Z W V → (M.mem (diagram H d) V ↔ Satisfies G W)) →
      M.mem (diagram H d) Y) :
    Receives G J t s := by
  obtain ⟨H,v,_,d,h,_,e,z,_,_,ab,law⟩ := g
  obtain ⟨_,_,b,_⟩ := p.axes _ _ _ (use _ _ z ab law) h.gauge
  exact top_comp a h.gauge.top e b

def Stage (M : ZFCModel.{0}) (k κ Y : M.obj) (classOf : GroupCode M → Prop) :=
  ∃ J : GroupCode M, ∃ s r, ProductModel J k Y s r ∧ classOf J ∧
    M.AtMost J.carrier κ ∧ WeightLE J s κ ∧
    ∀ (G : GroupCode M) t, Metrizable G t → WeightLE G t k → classOf G → Receives G J t s

/-- Separate, model-internal restricted products, still at the larger
    bound. No assertion of a K-sized universal elementary model is made. -/
theorem positive_product_stage (M : ZFCModel.{0}) (gch : M.GCH) :
    M.IsAleph M.omegaOne M.K ∧
    ∃ κ Q Z T C B, M.Next M.K κ ∧ M.Equinum (M.power M.K) κ ∧
    Roster M M.K Q Z T ∧ Together M M.K Q Z T C ∧ AbelianRoster M Z B ∧
    Stage M M.K κ Z (fun _ => True) ∧ Stage M M.K κ B Abelian ∧
    ∀ W, WordSystem M W → ∃ V, LawRoster M Z W V ∧ Stage M M.K κ V (fun G => Satisfies G W) := by
  obtain ⟨_,spec,_,_,κ,Q,_,Z,T,C,B,next,eq,q,_,_,_,size,r,c,ab,law,accept⟩ :=
    positive_group_diagrams M gch
  have hi : M.InfiniteCard κ := ⟨next.1,.inr (next.1.1.1 _ next.2.1 _ (omega_lt_K M))⟩
  have cp := count_power spec.1 eq
  have low := sub_bound (next.1.1.1 _ next.2.1)
  have build {Y} (sub : M.sub Y Z) : ∃ J : GroupCode M, ∃ s d, ProductModel J M.K Y s d ∧
      M.AtMost J.carrier κ ∧ WeightLE J s κ := by
    have L := subfamily r sub
    obtain ⟨J,s,d,p⟩ := product_model L q
    have bound := restricted_size J L p.group hi cp low (ZFCModel.trans (sub_bound sub) size)
    exact ⟨J,s,d,p,bound,weight_small J hi p.gauge bound⟩
  refine ⟨spec,κ,Q,Z,T,C,B,next,eq,r,c,ab,?_,?_,?_⟩
  · obtain ⟨J,s,d,p,b,w⟩ := build (Y := Z) (fun _ h => h)
    exact ⟨J,s,d,p,True.intro,b,w,fun G t a u _ =>
      receive_product G a.toGroupTopology (accept G t a u).2.2 p (fun _ _ z _ _ => z)⟩
  · obtain ⟨J,s,d,p,b,w⟩ := build ab.1
    exact ⟨J,s,d,p,restricted_abelian J (subfamily r ab.1) p.group
      (fun H u h => ((ab.2 H u).mp h).2),b,w,fun G t a u ag =>
      receive_product G a.toGroupTopology (accept G t a u).2.2 p (fun _ _ _ e _ => e.mpr ag)⟩
  · intro W valid
    obtain ⟨V,v⟩ := law W valid
    obtain ⟨J,s,d,p,b,w⟩ := build v.1
    exact ⟨V,v,J,s,d,p,restricted_words J (subfamily r v.1) p.group
      (fun H u h => ((v.2 H u).mp h).2),b,w,fun G t a u ag =>
      receive_product G a.toGroupTopology (accept G t a u).2.2 p
        (fun _ _ _ _ e => (e W V valid v).mpr ag)⟩

end IU1796.Ground
