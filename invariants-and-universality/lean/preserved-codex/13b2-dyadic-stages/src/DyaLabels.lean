import DyaClosure
/-! A uniform ground name for a subset given by a ground incidence graph.
No name or label choice depends on the filter. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}

open IU16410.CohenRealization
variable {G : Set V.obj}

noncomputable abbrev Ext (g : Generic (first V) G) := extension (pres V) g
noncomputable abbrev ck (g : Generic (first V) G) := check (pres V) g
noncomputable abbrev gen (g : Generic (first V) G) := filterObj (pres V) g

theorem labels (V : ZFCModel.{0}) (X : V.obj) :
    ∃ W f, V.Map f X W ∧ ∀ x, V.mem x X → Checked V (pres V).carrier x (V.app f x) := by
  let φ : GroundRelation V := fun s x u => Checked V (s 0) x u
  have d : InternallyCodedRelation V φ := fun ι i j => dChecked V (ι 0) i j
  obtain ⟨W,hW⟩ := ground_internal_witness_bound (ground_transitive_cover V) d
    (V.env (pres V).carrier) X
  obtain ⟨R,hR⟩ := V.relate X W (V.env (pres V).carrier)
    (fun s => Checked V (s 2) (s 0) (s 1)) (by apply dChecked)
  exact ⟨W,select hR (fun x h => hW x h (labels_total V _ _))⟩

def Hit (V : ZFCModel.{0}) (X N : V.obj) (B : V.obj → V.obj → Prop) :=
  (∀ u p, V.atPair N u p → Valid V p ∧
    ∃ x, V.mem x X ∧ Checked V (pres V).carrier x u ∧ B x p) ∧
  (∀ x p, V.mem x X → Valid V p → B x p →
    ∃ u, Checked V (pres V).carrier x u ∧ V.atPair N u p) ∧
  ∀ t, V.mem t N → ∃ u p, t = V.ordered u p

theorem make_name {X R : V.obj} {B : V.obj → V.obj → Prop}
    (hr : V.Rel X (pres V).carrier R B) : ∃ N, Hit V X N B := by
  obtain ⟨W,f,m,k⟩ := labels V X
  obtain ⟨N,hN⟩ := V.relate W (pres V).carrier (push f (V.env R))
    (fun s => ∃ x, V.atPair (s 2) x (s 0) ∧ V.atPair (s 3) x (s 1)) (by int16410)
  change V.Rel W (pres V).carrier N (fun u p => ∃ x, V.atPair f x u ∧ V.atPair R x p) at hN
  refine ⟨N,?_,?_,?_⟩
  · intro u p h
    obtain ⟨v,q,e,d,t⟩ := hN.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    obtain ⟨x,z,a⟩ := (hN.2 _ _ e d).mp h
    have hx := (pair_domain m z).1
    exact ⟨((pres V).valid _).mp d,x,hx,map_at m z ▸ k _ hx,(hr.2 _ _ hx d).mp a⟩
  · intro x p hx hp b
    have h := ((pres V).valid _).mpr hp
    exact ⟨_,k x hx,(hN.2 _ _ (m.2 _ hx).1 h).mpr ⟨_,(m.2 _ hx).2,(hr.2 _ _ hx h).mpr b⟩⟩
  · intro t b
    obtain ⟨u,p,_,_,e⟩ := hN.1 _ b
    exact ⟨u,p,e⟩

theorem hit_valued {X N : V.obj} {B : V.obj → V.obj → Prop}
    (h : Hit V X N B) (g : Generic (first V) G) (t : g.Domain) :
    (Ext g).mem t (g.name N) ↔ ∃ x, V.mem x X ∧ ck g x = t ∧ ∃ p ∈ G, B x p := by
  apply (g.members _ _).trans
  constructor
  · rintro ⟨u,p,hp,m,rfl⟩
    obtain ⟨_,x,hx,c,b⟩ := h.1 _ _ m
    exact ⟨x,hx,check_eq (pres V) g c,p,hp,b⟩
  · rintro ⟨x,hx,rfl,p,hp,b⟩
    obtain ⟨u,c,m⟩ := h.2.1 x p hx (g.valid _ hp) b
    exact ⟨u,p,hp,m,(check_eq (pres V) g c).symm⟩

theorem hit_iff {X N : V.obj} {B : V.obj → V.obj → Prop}
    (h : Hit V X N B) (g : Generic (first V) G) (x : V.obj) :
    (Ext g).mem (ck g x) (g.name N) ↔ V.mem x X ∧ ∃ p ∈ G, B x p := by
  rw [hit_valued h g]
  exact ⟨fun ⟨_,u,e,t⟩ => check_injective (pres V) g e ▸ (show _ ∧ _ from ⟨u,t⟩),
    fun ⟨u,t⟩ => ⟨_,u,rfl,t⟩⟩

theorem meet_set (g : Generic (first V) G) {d : V.obj}
    (dense : ∀ p, Valid V p → ∃ q, Refines (first V) q p ∧ V.mem q d) :
    ∃ p ∈ G, V.mem p d := by
  obtain ⟨p,h,b|no⟩ := g.ground d
  · exact ⟨p,h,b⟩
  · obtain ⟨q,e,m⟩ := dense p (g.valid _ h)
    exact (no q e m).elim

theorem meet_inputs (g : Generic (first V) G) {A : V.obj}
    (ha : V.sub A (C V)) (sm : Count V A) : ∃ p ∈ G, ∀ x, V.mem x A → Has V p x := by
  obtain ⟨d,hd⟩ := V.cut (pres V).carrier (V.env A)
    (fun s => ∀ x, V.mem x (s 1) → Has V (s 0) x) (by unfold Has; int16410)
  obtain ⟨p,gp,hp⟩ := meet_set g (d := d) (fun p h => by
    obtain ⟨q,t,b,_⟩ := extend_many h ha sm (zero_real V)
    exact ⟨q,t,(hd _).mpr ⟨((pres V).valid _).mpr t.1,b⟩⟩)
  exact ⟨p,gp,((hd _).mp hp).2⟩

theorem generic_value (g : Generic (first V) G) {x : V.obj} (hx : V.mem x (C V)) :
    ∃ y, V.mem y (C V) ∧ ∃ p ∈ G, V.atPair p x y := by
  have eq (i) (t : V.mem i (V.singleton x)) : i = x := ((V.laws.pair_spec _ _ _).mp t).elim id id
  obtain ⟨p,gp,h⟩ := meet_inputs g (A := V.singleton x) (fun i hi => (eq i hi).symm ▸ hx)
    (split_count (i := x) (fun i j u v _ => (eq i u).trans (eq j v).symm))
  obtain ⟨y,t⟩ := h x ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact ⟨y,(inputs (g.valid p gp) t).2,p,gp,t⟩

theorem unique_value (g : Generic (first V) G) {x y z p q : V.obj}
    (hp : p ∈ G) (u : V.atPair p x y) (hq : q ∈ G) (v : V.atPair q x z) : y = z := by
  obtain ⟨r,hr,e,b⟩ := g.directed _ hp _ hq
  have a : Valid V r := g.valid _ hr
  exact a.2.1 x y z (e.2.2 _ u) (b.2.2 _ v)

end IU13B2.Dyadic
