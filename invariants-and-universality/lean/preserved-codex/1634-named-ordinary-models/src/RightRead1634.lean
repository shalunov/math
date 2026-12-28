import CountableNet1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
  {A T σ a b c t E : ZFSet.{u}} {G : Set R.Conditions}

include B J in
theorem thin_read (h : Entries R omega σ T) (w : IsCohen M A omega Q) (g : Generic R G)
    (p : P.Conditions) (hp : p ∈ J.left G) (em : E ∈ M) (d : Thin J T p E)
    {n} (hn : n ∈ omega) :
    n ∈ val R G σ ↔ ∃ q ∈ J.right G, q.val ∈ E ∧ pair n (J.pack p q).val ∈ T := by
  rw [h.hit g _ hn]
  refine ⟨?_,fun ⟨q,l,_,x⟩ => ⟨_,(J.factors g p q).mpr ⟨hp,l⟩,x⟩⟩
  rintro ⟨r,hr,positive⟩
  by_contra bad
  let D := ZFSet.sep (fun z => ∃ q ∈ M, q ∈ E ∧ RecordsBit M T n p.val q ∧
    pair z q ∈ Q.orderCode) Q.carrier
  have a := P.down P.carrier_mem p.property
  have b := B.transitive B.nat hn
  have l := h.mem
  have o := Q.order_mem
  have dm : D ∈ M := B.sep Q.carrier_mem (by unfold RecordsBit; internal_def)
  have y := (J.project (B.axioms.basic.checkFragment R).toGroundBase g).2
  obtain ⟨q,hq,k⟩ := ground_avoid B y dm (by
    intro z hz m
    obtain ⟨_,x,_,xe,xp,zx⟩ := mem_sep.mp m
    let i : Q.Conditions := ⟨x,(pair_mem_prod.mp (Q.order_sub zx)).2⟩
    exact bad ⟨i,y.upward hz zx,xe,(records_iff J p i).mp xp⟩)
  obtain ⟨s,_,sr,sl⟩ := g.directed hr ((J.factors g p q).mpr ⟨hp,hq⟩)
  obtain ⟨u,v,rfl⟩ := J.unpack s
  obtain ⟨up,vq⟩ := (J.order u p v q).mp sl
  obtain ⟨j,hj,z⟩ := B.width (Q.down Q.carrier_mem v.property) (w.finite v)
  obtain ⟨i,ie,it,x,xv,xi⟩ := d n hn j hj u up v z
    (h.down (p := r) (q := J.pack u v) sr positive)
  exact k x (Q.trans (p := x) (q := v) (r := q) xv vq) (mem_sep.mpr
    ⟨x.property,_,Q.down Q.carrier_mem i.property,ie,(records_iff J p i).mpr it,xi⟩)

def Decodes (Q : InternalForcing M) (H : Set Q.Conditions) (S X : ZFSet.{u}) :=
  ∀ n ∈ omega, n ∈ X ↔ ∃ q ∈ H, pair n q.val ∈ S

include B J in
theorem small_reading (v : Levels M l a b c t) (u : IsCohen M t a P) (w : IsCohen M A omega Q)
    (r : Ranked M Q.carrier) (d : Ranked M (prod Q.carrier omega)) (g : Generic R G)
    {X} (m : X ∈ extension R G) :
    ∃ S ∈ M, S ⊆ prod omega Q.carrier ∧ Below M S omega ∧ Decodes Q (J.right G) S X := by
  obtain ⟨σ,hs,hn,rfl⟩ := (mem_extension R G X).mp m
  obtain ⟨T,h⟩ := entries_exist B R B.nat hs hn
  obtain ⟨p,hp,E,em,sub,small,j⟩ := countable_net B J v h u w r d g
  let S := relation omega E (fun n q => RecordsBit M T n p.val q)
  have a := P.down P.carrier_mem p.property
  have b := h.mem
  have sm : S ∈ M := B.rel B.nat em (by unfold RecordsBit; internal_def)
  refine ⟨S,sm,?_,?_,?_⟩
  · intro z m
    obtain ⟨_,n,i,q,o,rfl,_⟩ := mem_sep.mp m
    exact pair_mem_prod.mpr ⟨i,sub o⟩
  · let L := relation S (prod E omega) (fun x y =>
      ∃ n ∈ M, ∃ q ∈ M, x = pair n q ∧ y = pair q n)
    have ym := B.space.prod em B.nat
    have lm : L ∈ M := B.rel sm ym (by internal_def)
    refine B.compose sm B.nat ⟨L,lm,⟨fun _ e => (mem_sep.mp e).1,?_⟩,?_⟩
      (B.times_omega em small)
    · intro z t
      obtain ⟨_,n,i,q,o,rfl,_⟩ := mem_sep.mp t
      refine ⟨pair q n,rel_mem.mpr ⟨t,pair_mem_prod.mpr ⟨o,i⟩,
        _,B.transitive B.nat i,_,B.transitive em o,rfl,rfl⟩,?_⟩
      intro y e
      obtain ⟨_,_,_,_,_,_,k,rfl⟩ := rel_mem.mp e
      obtain ⟨rfl,rfl⟩ := pair_inj.mp k
      rfl
    intro x y z a b
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := rel_mem.mp a
    obtain ⟨_,_,_,_,_,_,rfl,e⟩ := rel_mem.mp b
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rfl
  intro n l
  rw [thin_read B J h w g p hp em j l]
  exact ⟨fun ⟨q,y,o,x⟩ => ⟨q,y,rel_mem.mpr ⟨l,o,(records_iff J p q).mpr x⟩⟩,
    fun ⟨q,y,x⟩ => ⟨q,y,(rel_mem.mp x).2.1,(records_iff J p q).mp (rel_mem.mp x).2.2⟩⟩

end IU1634.Internal
