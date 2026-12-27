import DyaComparison
/-! The actual second preorder uses the function read by the first filter. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {G : Set V.obj} {s t u H K J i x y f : V.obj}

theorem Out.mono (sub : V.sub t s) (h : Out V V.omega (C V) t i x y) :
    Out V V.omega (C V) s i x y := by
  obtain ⟨a,k,b,v,d,r,m⟩ := h
  exact ⟨a,k,b,v,d,sub _ r,m⟩

theorem out_unique (h : Stem V V.omega (C V) s) (hi : V.mem i V.omega)
    {v w : V.obj} (p : Out V V.omega (C V) s i x v) (q : Out V V.omega (C V) s i x w) :
    v = w := by
  obtain ⟨l,_,terms,b⟩ := h
  have p' := p
  obtain ⟨hv,k,hk,a,ha,r,_⟩ := p'
  obtain ⟨j,hj,t⟩ := terms _ (b _ hi _ hk _ ha _ hv r)
  obtain ⟨_,_,_,uniq⟩ := term_total t hj x
  exact (uniq _ p).trans (uniq _ q).symm

theorem refl_compare (A : Stock V) (m : V.Map f (C V) (C V))
    (h : PairOK A s H) : Compare V V.omega (C V) f s H s H := by
  refine ⟨fun _ t => t,fun _ t => t,?_⟩
  intro x hx
  have b := ((A.handsets _).mp h.2.1).1 _ hx
  exact ⟨_,(m.2 _ b).1,(m.2 _ b).2,fun _ _ no v d o => (no ⟨v,d,o⟩).elim⟩

theorem trans_compare (m : V.Map f (C V) (C V)) (h : Stem V V.omega (C V) s)
    (p : Compare V V.omega (C V) f s H t K)
    (q : Compare V V.omega (C V) f t K u J) :
    Compare V V.omega (C V) f s H u J := by
  refine ⟨fun _ a => p.1 _ (q.1 _ a),fun _ a => p.2.1 _ (q.2.1 _ a),?_⟩
  intro x hx
  obtain ⟨y,hy,b,d⟩ := q.2.2 _ hx
  obtain ⟨z,_,c,e⟩ := p.2.2 _ (q.2.1 _ hx)
  have eq := (map_at m c).symm.trans (map_at m b)
  subst z
  refine ⟨y,hy,b,?_⟩
  intro i hi no v hv out
  by_cases a : Active V V.omega (C V) t i x
  · obtain ⟨w,hw,ow⟩ := a
    have l := out_unique h hi (Out.mono p.1 ow) out
    subst w
    exact d i hi no v hv ow
  · exact e i hi a v hv out

def second (A : Stock V) (f : V.obj) (m : V.Map f (C V) (C V)) :
    IU11121.Forcing.Order V.toSets where
  valid := fun r => V.mem r A.Q
  below := fun p q => Edge V V.omega (C V) f (V.ordered p q)
  refl := by
    intro p hp
    obtain ⟨s,H,h,rfl⟩ := split_stock A hp
    exact (edge_pair _ _ _ _ _ _ _ _).mpr (refl_compare A m h)
  trans := by
    intro p q r hp hq hr e d
    obtain ⟨s,H,hs,rfl⟩ := split_stock A hp
    obtain ⟨t,K,_,rfl⟩ := split_stock A hq
    obtain ⟨u,J,_,rfl⟩ := split_stock A hr
    exact (edge_pair _ _ _ _ _ _ _ _).mpr (trans_compare m hs.2.2
      ((edge_pair _ _ _ _ _ _ _ _).mp e) ((edge_pair _ _ _ _ _ _ _ _).mp d))

noncomputable def successor (A : Stock V) (g : Generic (first V) G) :=
  second (refresh A g) (F g) (real_assignment g)

theorem compare_at (A : Stock V) (g : Generic (first V) G) {a b : V.obj}
    (ua : V.mem a A.Q) (ub : V.mem b A.Q) :
    (successor A g).below ((emb g).j a) ((emb g).j b) ↔
      ∃ p ∈ G, Edge V V.omega (C V) p (V.ordered a b) := by
  obtain ⟨s,H,_,rfl⟩ := split_stock A ua
  obtain ⟨t,K,ht,rfl⟩ := split_stock A ub
  let e := emb g
  change Edge (Ext g) _ _ _ ((Ext g).ordered (e.j _) (e.j _)) ↔ _
  rw [e.ordered,e.ordered]
  apply (edge_pair (Ext g) _ _ (F g) _ _ _ _).trans
  apply (compare_generic A g ht s H).trans
  exact exists_congr fun _ => and_congr_right fun _ => (edge_pair _ _ _ _ _ _ _ _).symm

theorem edge_valuation (A : Stock V) {N : V.obj} (h : EdgeName A N)
    (g : Generic (first V) G) (a b : (Ext g).obj) :
    (Ext g).atPair (g.name N) a b ↔ Refines (successor A g) a b := by
  let e := emb g
  obtain ⟨X,hX,t⟩ := h
  constructor
  · intro m
    obtain ⟨z,hz,l,r⟩ := (hit_valued t g ((Ext g).ordered a b)).mp m
    obtain ⟨u,v,hu,hv,rfl⟩ := (hX _).mp hz
    have eq : (Ext g).ordered (e.j u) (e.j v) = (Ext g).ordered a b :=
      (e.ordered _ _).symm.trans l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := Ext g) eq
    exact ⟨(e.mem _ _).mpr hu,(e.mem _ _).mpr hv,(compare_at A g hu hv).mpr r⟩
  · rintro ⟨ha,hb,d⟩
    obtain ⟨u,hu,rfl⟩ := (e.members A.Q _).mp ha
    obtain ⟨v,hv,rfl⟩ := (e.members A.Q _).mp hb
    exact (hit_valued t g _).mpr ⟨V.ordered u v,(product_entry hX _ _).mpr ⟨hu,hv⟩,
      e.ordered _ _,(compare_at A g hu hv).mp d⟩

noncomputable def secondPresentation (A : Stock V) {N : V.obj} (h : EdgeName A N)
    (g : Generic (first V) G) : Presentation (successor A g) where
  carrier := (refresh A g).Q
  edges := g.name N
  valid := fun _ => Iff.rfl
  edge := edge_valuation A h g

end IU13B2.Dyadic
