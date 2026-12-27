import DyaLabels
/-! Literal name, totality, and recovery of the first generic by graph inclusion. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {G : Set V.obj} {X N p x y : V.obj}

def UnionName (V : ZFCModel.{0}) (N : V.obj) :=
  ∃ X, V.Product (C V) (C V) X ∧ Hit V X N (fun t p => V.mem t p)

theorem union_exists (V : ZFCModel.{0}) : ∃ N, UnionName V N := by
  obtain ⟨T,hT⟩ := V.cartesian (C V) (C V)
  obtain ⟨R,hR⟩ := V.relate T (pres V).carrier (V.env T)
    (fun s => V.mem (s 0) (s 1)) (by int16410)
  obtain ⟨N,h⟩ := make_name hR
  exact ⟨N,T,hT,h⟩

noncomputable def unionName (V : ZFCModel.{0}) := (union_exists V).choose
noncomputable def F (g : Generic (first V) G) := g.name (unionName V)

theorem f_val (g : Generic (first V) G) :
    (Ext g).Val (gen g) (ck g (unionName V)) (F g) :=
  literal_val (pres V) g _

theorem f_members (g : Generic (first V) G) (t : g.Domain) :
    (Ext g).mem t (F g) ↔ ∃ p ∈ G, (Ext g).mem t (ck g p) := by
  obtain ⟨T,hT,h⟩ := (union_exists V).choose_spec
  apply (hit_valued h g _).trans
  constructor
  · rintro ⟨x,_,rfl,p,hp,u⟩
    exact ⟨p,hp,(old_iff (pres V) g _ _).mpr u⟩
  · rintro ⟨p,hp,u⟩
    obtain ⟨x,hx,rfl⟩ := (old_members (pres V) g _ _).mp u
    have v : Valid V p := g.valid _ hp
    exact ⟨x,(hT _).mpr (v.1 _ hx),rfl,p,hp,hx⟩

theorem f_union (g : Generic (first V) G) : F g = (Ext g).sUnion (gen g) := by
  apply (Ext g).laws.ext
  intro t
  apply (f_members g t).trans
  apply Iff.trans _ ((Ext g).laws.union_spec _ _).symm
  constructor
  · exact fun ⟨p,hp,t⟩ => ⟨ck g p,(in_filter (pres V) g p).mpr hp,t⟩
  · rintro ⟨b,hb,u⟩
    obtain ⟨p,hp,rfl⟩ := (filter_mem (pres V) g _).mp hb
    exact ⟨p,hp,u⟩

theorem f_bit (g : Generic (first V) G) (x y : V.obj) :
    (Ext g).atPair (F g) (ck g x) (ck g y) ↔ ∃ p ∈ G, V.atPair p x y := by
  unfold Sets.atPair
  apply (f_members g _).trans
  exact exists_congr fun _ => and_congr_right fun _ => old_edge (pres V) g _ _ _

theorem f_total (g : Generic (first V) G) :
    (Ext g).Map (F g) (ck g (C V)) (ck g (C V)) := by
  have rel : (Ext g).Rel (ck g (C V)) (ck g (C V)) (F g) ((Ext g).atPair (F g)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro t ht
    obtain ⟨p,hp,m⟩ := (f_members g t).mp ht
    obtain ⟨u,h,rfl⟩ := (old_members (pres V) g _ _).mp m
    have v : Valid V p := g.valid _ hp
    obtain ⟨x,y,a,b,rfl⟩ := v.1 _ h
    exact ⟨ck g x,ck g y,(old_iff (pres V) g _ _).mpr a,(old_iff (pres V) g _ _).mpr b,
      old_ordered (pres V) g _ _⟩
  refine (rel.map ?_).1
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (old_members (pres V) g _ _).mp hx
  obtain ⟨y,hy,p,hp,b⟩ := generic_value g hu
  refine ⟨ck g y,(old_iff (pres V) g _ _).mpr hy,(f_bit g _ _).mpr ⟨p,hp,b⟩,?_⟩
  intro w hw t
  obtain ⟨z,_,rfl⟩ := (old_members (pres V) g _ _).mp hw
  obtain ⟨q,hq,d⟩ := (f_bit g _ _).mp t
  exact congrArg (ck g) (unique_value g hq d hp b)

theorem f_at (g : Generic (first V) G) (hp : p ∈ G) (t : V.atPair p x y) :
    (Ext g).app (F g) (ck g x) = ck g y :=
  map_at (f_total g) ((f_bit g _ _).mpr ⟨p,hp,t⟩)

theorem dyadic_zero (g : Generic (first V) G) (hx : V.mem x (C V))
    (e : Eventual V V.omega x) : (Ext g).app (F g) (ck g x) = (Ext g).empty := by
  obtain ⟨p,hp⟩ := g.nonempty
  have h : Valid V p := g.valid _ hp
  exact f_at g hp (h.2.2.2 _ hx e)

theorem recover (g : Generic (first V) G) (v : Valid V p) :
    p ∈ G ↔ (Ext g).sub (ck g p) (F g) := by
  constructor
  · exact fun hp t ht => (f_members g t).mpr ⟨p,hp,ht⟩
  · intro sub
    obtain ⟨A,k,s,m⟩ := asMap v
    obtain ⟨q,hq,b⟩ := meet_inputs g s k
    apply g.weaker q hq p
    refine ⟨g.valid _ hq,v,?_⟩
    intro t ht
    obtain ⟨i,hi,rfl⟩ := m.1 _ ht
    obtain ⟨z,e⟩ := b i hi
    have h : (Ext g).atPair (F g) (ck g i) (ck g (V.app p i)) :=
      sub _ ((old_edge (pres V) g _ _ _).mpr ht)
    obtain ⟨r,hr,d⟩ := (f_bit g _ _).mp h
    exact unique_value g hq e hr d ▸ e

end IU13B2.Dyadic
