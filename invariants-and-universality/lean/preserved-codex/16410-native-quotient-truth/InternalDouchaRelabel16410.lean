import InternalDouchaRoster16410
import SINNeighborhood16410

/-! Actual relabeling of a model-coded metric group into the ordinal
roster. The group operations and every rational cut are carried by
internal graph objects. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12500000

namespace IU16410.DouchaRoster
open ZFCModel
open SINMetric (product_mem inverse_mem)
variable {M : ZFCModel.{0}}

private theorem range_relabel {A k f : M.obj} (F : M.Map f A k) :
    ∃ U, M.sub U k ∧ M.Map f A U ∧ M.Onto f A U := by
  obtain ⟨U,hU⟩ := M.cut k (M.env f)
    (fun s => ∃ x, M.atPair (s 1) x (s 0)) (by sets16410)
  change ∀ u, M.mem u U ↔ M.mem u k ∧ ∃ x, M.atPair f x u at hU
  refine ⟨U,fun _ h => ((hU _).mp h).1,⟨F.1,?_⟩,?_⟩
  · intro x hx
    exact ⟨(hU _).mpr ⟨(F.2 _ hx).1,x,(F.2 _ hx).2⟩,(F.2 _ hx).2⟩
  · intro y hy
    obtain ⟨_,x,h⟩ := (hU _).mp hy
    exact ⟨x,(pair_domain F h).1,map_at F h⟩

private theorem multiplication_chart (G : GroupCode M) {U P f g : M.obj}
    (F : M.Map f G.carrier U) (V : M.Map g U G.carrier) (p : M.Product U U P) :
    ∃ m, M.Map m P U ∧
      ∀ x y, M.mem x U → M.mem y U →
        M.productAt m x y = M.app f (G.prod (M.app g x) (M.app g y)) := by
  obtain ⟨D,hD,bm⟩ := G.binary
  obtain ⟨R,hR⟩ := M.relate P U (push g (push G.mul (M.env f)))
    (fun s => ∃ x y a b c xy, s 0 = M.ordered x y ∧ M.atPair (s 2) x a ∧ M.atPair (s 2) y b ∧
      xy = M.ordered a b ∧ M.atPair (s 3) xy c ∧ M.atPair (s 4) c (s 1)) (by sets16410)
  change M.Rel P U R (fun xy z => ∃ x y a b c ab, xy = M.ordered x y ∧ M.atPair g x a ∧ M.atPair g y b ∧
    ab = M.ordered a b ∧ M.atPair G.mul ab c ∧ M.atPair f c z) at hR
  obtain ⟨m,mm,rd⟩ := select hR fun u hu => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp hu
    have r := bm.2 _ ((hD _).mpr ⟨_,_,(V.2 _ hx).1,(V.2 _ hy).1,rfl⟩)
    exact ⟨_,(F.2 _ r.1).1,x,y,_,_,_,_,rfl,(V.2 _ hx).2,(V.2 _ hy).2,rfl,r.2,(F.2 _ r.1).2⟩
  refine ⟨m,mm,fun x y hx hy => ?_⟩
  obtain ⟨x',y',a,b,c,_,e,xa,yb,rfl,abc,fc⟩ := rd _ ((p _).mpr ⟨x,y,hx,hy,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact (map_at F fc).symm.trans (congrArg (M.app f) ((map_at bm abc).symm.trans
    (by rw [← map_at V xa,← map_at V yb]; rfl)))

private theorem inverse_chart (G : GroupCode M) {U f g : M.obj}
    (F : M.Map f G.carrier U) (V : M.Map g U G.carrier) :
    ∃ v, M.Map v U U ∧ ∀ x, M.mem x U → M.app v x = M.app f (G.inverse (M.app g x)) := by
  obtain ⟨R,hR⟩ := M.relate U U (push g (push G.inv (M.env f)))
    (fun s => ∃ a b, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) a b ∧ M.atPair (s 4) b (s 1))
    (by sets16410)
  change M.Rel U U R (fun x z => ∃ a b, M.atPair g x a ∧ M.atPair G.inv a b ∧ M.atPair f b z) at hR
  obtain ⟨v,vm,rd⟩ := select hR fun x hx => by
    have a := V.2 _ hx
    have b := G.unary.2 _ a.1
    exact ⟨_,(F.2 _ b.1).1,_,_,a.2,b.2,(F.2 _ b.1).2⟩
  refine ⟨v,vm,fun x hx => ?_⟩
  obtain ⟨a,b,xa,ab,bv⟩ := rd x hx
  exact (map_at F bv).symm.trans (congrArg (M.app f) ((map_at G.unary ab).symm.trans
    (congrArg G.inverse (map_at V xa).symm)))

private theorem metric_chart (G : GroupCode M) {U P g d : M.obj}
    (V : M.Map g U G.carrier) (p : M.Product U U P) :
    ∃ e, ∀ x y, M.mem x U → M.mem y U → ∀ q : Radius M,
      (q.small e x y ↔ q.small d (M.app g x) (M.app g y)) := by
  obtain ⟨Q,hQ⟩ := M.cartesian M.omega M.omega
  obtain ⟨e,he⟩ := M.relate P Q (push g (M.env d))
    (fun s => ∃ x y a b ab, s 0 = M.ordered x y ∧ M.atPair (s 2) x a ∧ M.atPair (s 2) y b ∧
      ab = M.ordered a b ∧ M.atPair (s 3) ab (s 1)) (by sets16410)
  change M.Rel P Q e (fun xy r => ∃ x y a b ab, xy = M.ordered x y ∧ M.atPair g x a ∧ M.atPair g y b ∧
    ab = M.ordered a b ∧ M.atPair d ab r) at he
  refine ⟨e,fun x y hx hy q => ?_⟩
  have hp := (p (M.ordered x y)).mpr ⟨x,y,hx,hy,rfl⟩
  have hr := (hQ (M.ordered q.num q.den)).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  unfold Radius.small
  refine (he.2 _ _ hp hr).trans ⟨?_,?_⟩
  · rintro ⟨u,v,a,b,_,p,ua,vb,rfl,hit⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj p
    rw [map_at V ua,map_at V vb]
    exact hit
  · exact fun h => ⟨x,y,_,_,_,rfl,(V.2 _ hx).2,(V.2 _ hy).2,rfl,h⟩

/-- Relabel on an actual subset of the target ordinal, preserving the
whole internal group and the two-sided rational metric comparison. -/
theorem relabel_metric (G : GroupCode M) {k d : M.obj} (h : M.AtMost G.carrier k) :
    ∃ (H : GroupCode M) (f e : M.obj), M.sub H.carrier k ∧ Embedding G H f ∧ M.Onto f G.carrier H.carrier ∧
      ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
        (q.small d x y ↔ q.small e (M.app f x) (M.app f y)) := by
  obtain ⟨f,fm,fi⟩ := h
  obtain ⟨U,Uk,F,fo⟩ := range_relabel fm
  obtain ⟨g,gm,_,_,gi⟩ := inverse F fi fo
  obtain ⟨P,hP⟩ := M.cartesian U U
  obtain ⟨m,mm,mread⟩ := multiplication_chart G F gm hP
  obtain ⟨v,vm,vread⟩ := inverse_chart G F gm
  obtain ⟨e,eread⟩ := metric_chart (d := d) G gm hP
  have mp (a b : M.obj) (ha : M.mem a G.carrier) (hb : M.mem b G.carrier) :
      M.productAt m (M.app f a) (M.app f b) = M.app f (G.prod a b) := by
    rw [mread _ _ (F.2 _ ha).1 (F.2 _ hb).1,gi _ ha,gi _ hb]
  have vp (a : M.obj) (ha : M.mem a G.carrier) :
      M.app v (M.app f a) = M.app f (G.inverse a) := by rw [vread _ (F.2 _ ha).1,gi _ ha]
  let H : GroupCode M :=
    ⟨U,m,M.app f G.id,v,(F.2 _ G.unit_mem).1,⟨P,hP,mm⟩,vm,by
      intro x y z hx hy hz
      obtain ⟨a,ha,rfl⟩ := fo _ hx
      obtain ⟨b,hb,rfl⟩ := fo _ hy
      obtain ⟨c,hc,rfl⟩ := fo _ hz
      rw [mp a b ha hb,mp b c hb hc,mp _ c (product_mem G ha hb) hc,mp a _ ha (product_mem G hb hc)]
      exact congrArg (M.app f) (G.assoc _ _ _ ha hb hc),
    by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := fo _ hx
      rw [mp _ _ G.unit_mem ha,mp _ _ ha G.unit_mem]
      exact ⟨congrArg (M.app f) (G.unit_law _ ha).1,congrArg (M.app f) (G.unit_law _ ha).2⟩,
    by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := fo _ hx
      rw [vp _ ha,mp _ _ (inverse_mem G ha) ha,mp _ _ ha (inverse_mem G ha)]
      exact ⟨congrArg (M.app f) (G.inv_law _ ha).1, congrArg (M.app f) (G.inv_law _ ha).2⟩⟩
  refine ⟨H,f,e,Uk,⟨⟨F,rfl,fun x y hx hy => (mp x y hx hy).symm⟩,fi⟩,fo,?_⟩
  intro x y hx hy q
  rw [eread _ _ (F.2 _ hx).1 (F.2 _ hy).1,gi _ hx,gi _ hy]

/-- A single internally small roster covers arbitrary small original
carriers by a relabeling, rather than assuming they are subsets of the
label ordinal. Every old radius is conserved under that map. -/
theorem metric_roster_covers_small (gch : M.GCH) {k : M.obj}
    (hk : M.InfiniteCard k) (small : M.mem k M.K) :
    ∃ R c, M.mem c M.K ∧ M.AtMost R c ∧
      ∀ (G : GroupCode M) (_s d : M.obj), M.AtMost G.carrier k →
        ∃ (H : GroupCode M) (f e : M.obj), M.mem (Diagram M H.carrier H.mul H.id H.inv e) R ∧
          Embedding G H f ∧ M.Onto f G.carrier H.carrier ∧
          ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
            (q.small d x y ↔ q.small e (M.app f x) (M.app f y)) := by
  obtain ⟨R,c,cK,card,covered⟩ := metric_diagram_roster gch hk small
  refine ⟨R,c,cK,card,?_⟩
  intro G s d h
  obtain ⟨H,f,e,sub,emb,onto,rel⟩ := relabel_metric G h
  obtain ⟨e',hr,normalize⟩ := covered H s e sub
  exact ⟨H,f,e',hr,emb,onto,fun x y hx hy q => (rel _ _ hx hy q).trans
    (normalize _ _ (emb.1.1.2 _ hx).1 (emb.1.1.2 _ hy).1 q)⟩

end IU16410.DouchaRoster

#print axioms IU16410.DouchaRoster.relabel_metric
#print axioms IU16410.DouchaRoster.metric_roster_covers_small
