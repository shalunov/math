import OpenFromCuts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {d Q Z : M.obj}

theorem metrizable_gauge (g : LeftGauge G t d) : Metrizable G t := by
  refine ⟨g.top,?_,?_⟩
  · intro x y hx hy ne
    obtain ⟨q,r,sum,no⟩ := g.separates _ _ hx hy ne
    obtain ⟨U,hu,u⟩ := g.balls _ hx q
    obtain ⟨V,hv,v⟩ := g.balls _ hy q
    refine ⟨U,V,hu,hv,(u _).mpr ⟨hx,g.diag _ hx q⟩,(v _).mpr ⟨hy,g.diag _ hy q⟩,?_⟩
    intro z zu zv
    obtain ⟨hz,xz⟩ := (u _).mp zu
    exact no (g.triangle _ _ _ hx hz hy q q r sum xz
      (g.symm _ _ hy hz q ((v _).mp zv).2))
  · obtain ⟨Q,h,count⟩ := fractions M
    obtain ⟨e,me,o⟩ := enumerate (h.has (twoRadius M)) count
    obtain ⟨P,p⟩ := M.cartesian G.carrier Q
    obtain ⟨F,m,v⟩ := all_balls G g h p
    obtain ⟨b,mb,_,u,c⟩ := index_balls G h me o g p m v
    obtain ⟨R,r⟩ := M.relate G.carrier M.omega (M.env b)
      (fun s => ∃ V, M.atPair (s 2) (s 1) V ∧ M.mem (s 0) V) (by sets16410)
    change M.Rel G.carrier M.omega R (fun x n => ∃ V, M.atPair b n V ∧ M.mem x V) at r
    refine ⟨R,fun U hu eu => ?_⟩
    obtain ⟨n,hn,sub⟩ := c _ ⟨hu,eu⟩
    obtain ⟨hV,eV⟩ := mb.2 _ hn
    refine ⟨n,_,hn,hV,u _ hn,sub,fun y => ⟨fun h =>
      (r.2 _ _ (g.top.subsets _ hV _ h) hn).mpr ⟨_,eV,h⟩,?_⟩⟩
    intro hit
    obtain ⟨_,_,V,v,hy⟩ := (domain_rel r y n).mp hit
    exact (map_at mb v).symm ▸ hy

theorem gauge_embedding {H : GroupCode M} {s r f : M.obj}
    (g : LeftGauge G t d) (j : LeftGauge H s r) (e : Embedding G H f)
    (iso : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
      q.small r (M.app f x) (M.app f y) ↔ q.small d x y) :
    TopEmbedding G H t s f := by
  have m := e.1.1
  refine ⟨e,?_,?_⟩
  · intro V hv x hx hit
    obtain ⟨q,sub⟩ := j.basis _ (m.2 _ hx).1 _ hv hit
    obtain ⟨U,hu,u⟩ := g.balls x hx q
    refine ⟨U,hu,(u _).mpr ⟨hx,g.diag _ hx q⟩,?_⟩
    intro y yu
    obtain ⟨hy,cut⟩ := (u _).mp yu
    exact sub _ (m.2 _ hy).1 ((iso _ _ hx hy q).mpr cut)
  · intro U hu x hx xu
    obtain ⟨q,sub⟩ := g.basis _ hx _ hu xu
    have fx := (m.2 _ hx).1
    obtain ⟨V,hv,v⟩ := j.balls _ fx q
    exact ⟨V,hv,(v _).mpr ⟨fx,j.diag _ fx q⟩,fun y hy hit =>
      sub _ hy ((iso _ _ hx hy q).mp ((v _).mp hit).2)⟩

theorem top_comp {G H J : GroupCode M} {s t u f b : M.obj}
    (a : GroupTopology G s) (h : GroupTopology H t)
    (e : TopEmbedding G H s t f) (j : TopEmbedding H J t u b) :
    ∃ l, TopEmbedding G J s u l := by
  have m := e.1.1.1
  have n := j.1.1.1
  obtain ⟨l,p,r⟩ := post m n
  refine ⟨l,⟨⟨p,?_,?_⟩,?_⟩,?_,?_⟩
  · rw [r _ G.unit_mem,e.1.1.2.1,j.1.1.2.1]
  · intro x y hx hy
    rw [r _ (product_mem G hx hy),e.1.1.2.2 _ _ hx hy,
      j.1.1.2.2 _ _ (m.2 _ hx).1 (m.2 _ hy).1,r _ hx,r _ hy]
  · intro x y hx hy eq
    rw [r _ hx,r _ hy] at eq
    exact e.1.2 _ _ hx hy (j.1.2 _ _ (m.2 _ hx).1 (m.2 _ hy).1 eq)
  · intro V hv x hx hit
    rw [r _ hx] at hit
    obtain ⟨W,hw,fw,c⟩ := j.2.1 _ hv _ (m.2 _ hx).1 hit
    obtain ⟨U,hu,xu,q⟩ := e.2.1 _ hw _ hx fw
    refine ⟨U,hu,xu,fun y yu => ?_⟩
    rw [r _ (a.subsets _ hu _ yu)]
    exact c _ (q _ yu)
  · intro U hu x hx xu
    obtain ⟨W,hw,fw,c⟩ := e.2.2 _ hu _ hx xu
    obtain ⟨V,hv,fv,q⟩ := j.2.2 _ hw _ (h.subsets _ hw _ fw) fw
    rw [r _ hx]
    refine ⟨V,hv,fv,fun y hy hit => ?_⟩
    rw [r _ hy] at hit
    exact c _ hy (q _ (m.2 _ hy).1 hit)

def Receives (G H : GroupCode M) (t s : M.obj) := ∃ f, TopEmbedding G H t s f

/-- Initial model for the language of rational tests. It may still be large. -/
structure ProductModel (k Z t d : M.obj) : Prop where
  group : Restricted G k Z
  sup : SupGraph G Z d
  gauge : LeftGauge G t d
  metrizable : Metrizable G t
  axes : ∀ (H : GroupCode M) r s, M.mem (diagram H r) Z → LeftGauge H s r →
    ∃ f, Axis G H Z r f ∧ TopEmbedding H G s t f ∧
      ∀ x y, M.mem x H.carrier → M.mem y H.carrier → ∀ q : Radius M,
        q.small d (M.app f x) (M.app f y) ↔ q.small r x y

theorem product_model (L : Family M k Q Z) (h : Fractions M Q) :
    ∃ G : GroupCode M, ∃ t d, ProductModel G k Z t d := by
  obtain ⟨J,R⟩ := restricted_group L
  obtain ⟨r,d⟩ := sup_graph J L R h
  obtain ⟨s,g⟩ := gauge_of_core J h (sup_core J L h R d)
  refine ⟨J,s,r,R,d,g,metrizable_gauge J g,?_⟩
  intro H b t z u
  obtain ⟨f,a⟩ := coordinate_axis J L R z
  have iso := fun x y (hx : M.mem x H.carrier) (hy : M.mem y H.carrier) =>
    axis_isometry J L z d a hx hy
  exact ⟨f,a,gauge_embedding H u g a.embedding iso,iso⟩

end IU1796.Ground
