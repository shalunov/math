import CrossFilter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable (e : Inclusion M V) (B : Stock V) (g : Generic (first M) G)
    (h : Generic (first V) H) {Y : Set (Ext h).obj}

def induced (e : Inclusion M V) (g : Generic (first M) G) (h : Generic (first V) H)
    (Y : Set (Ext h).obj) : Set (Ext g).obj :=
  { x | ∃ u, M.mem u A.Q ∧ (emb g).j u = x ∧ (emb h).j (e.j u) ∈ Y }

theorem induced_iff {u : M.obj} (hu : M.mem u A.Q) :
    (emb g).j u ∈ induced (A := A) e g h Y ↔ (emb h).j (e.j u) ∈ Y := by
  refine ⟨?_,fun b => ⟨u,hu,rfl,b⟩⟩
  rintro ⟨t,_,k,f⟩
  exact (emb g).inj _ _ k ▸ f

theorem induced_dense [Countable M.obj] (name : EdgeName A N)
    (tr : Trace e G H) (reflect : PacketReflection e A B N g) (k : Generic (successor B h) Y)
    (D : (Ext g).obj) (d : DenseOn (Ext g) (refresh A g).Q (g.name N) D) :
    ∃ x, (Ext g).mem x D ∧ x ∈ induced (A := A) e g h Y := by
  obtain ⟨U,u,m⟩ := maximal_inside (A := refresh A g)
    (graph_order (secondPresentation A name g)) d
  obtain ⟨S,s,_,eq,p⟩ := predense e B name g h tr reflect ((successor_maximal A name g U).mp m)
  obtain ⟨W,w⟩ := edge_name B
  obtain ⟨y,hy,l⟩ := meet_predense (secondPresentation B w h) k p
  obtain ⟨t,ht,rfl⟩ := ((emb h).members _ _).mp hy
  obtain ⟨z,hz,rfl⟩ := (e.members _ _).mp ht
  exact ⟨_,u _ (eq ▸ ((emb g).mem _ _).mpr hz),z,s _ hz,rfl,l⟩

theorem induced_generic [Countable M.obj] (name : EdgeName A N)
    (tr : Trace e G H) (reflect : PacketReflection e A B N g)
    (k : Generic (successor B h) Y) {u : M.obj} (hu : M.mem u A.Q)
    (start : (emb h).j (e.j u) ∈ Y) :
    Generic (successor A g) (induced (A := A) e g h Y) := by
  apply meets_generic (secondPresentation A name g)
  apply filter_of_meeting (graph_order (secondPresentation A name g)) _ _ _ _
    (induced_dense e B g h name tr reflect k)
  · rintro _ ⟨x,hx,rfl,_⟩
    exact ((emb g).mem _ _).mpr hx
  · exact ⟨_,u,hu,rfl,start⟩
  · rintro _ y ⟨x,hx,rfl,t⟩ hy r
    obtain ⟨z,hz,rfl⟩ := ((emb g).members A.Q _).mp hy
    exact ⟨z,hz,rfl,k.weaker _ t _ ⟨k.valid _ t,((emb h).mem _ _).mpr (carrier_up e B hz),
      (compared e B g h tr hx hz).mpr ((edge_valuation A name g _ _).mp r).2.2⟩⟩
  · rintro _ ⟨x,hx,rfl,s⟩ _ ⟨y,hy,rfl,t⟩
    obtain ⟨z,_,r,l⟩ := k.directed _ s _ t
    exact (successor_common A name g _ _).mpr ((compatible e B g h tr hx hy).mp ⟨z,r,l⟩)

end IU13B2.Dyadic.Cross
