import RelayLevyDenseNative
import CrossNames

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension

namespace IU13B2.Dyadic.InternalTree.Loom

theorem levy_generic_union_surjects {V : ZFCModel.{0}} {δ : V.obj} {G : Set V.obj}
    (g : Generic (levyOrder V δ) G) (nonempty : ∃ a, V.mem a δ) :
    let M := levyPresentation V δ
    let E := extension M g
    let Q := E.sUnion (filterObj M g)
    E.Map Q E.omega (check M g δ) ∧
      ∀ a, E.mem a (check M g δ) → ∃ i, E.mem i E.omega ∧ E.atPair Q i a := by
  intro M E Q
  let e := Cross.checkInclusion M g
  change E.Map Q E.omega (e.j δ) ∧
      ∀ a, E.mem a (e.j δ) → ∃ i, E.mem i E.omega ∧ E.atPair Q i a
  obtain ⟨a₀,ha₀⟩ := nonempty
  have qm (z : E.obj) : E.mem z Q ↔ ∃ p ∈ G, ∃ t, V.mem t p ∧ e.j t = z := by
    change E.mem z (E.sUnion (filterObj M g)) ↔ _
    refine (E.laws.union_spec (show E.obj from filterObj M g) z).trans ?_
    constructor
    · rintro ⟨v,v₀,zv⟩
      obtain ⟨p,hp,rfl⟩ := (extension_spec M g).2.2.1 v |>.mp v₀
      obtain ⟨t,ht,rfl⟩ := (e.members _ _).mp zv
      exact ⟨p,hp,t,ht,rfl⟩
    · rintro ⟨p,hp,t,ht,rfl⟩
      exact ⟨e.j p,((extension_spec M g).2.2.1 _).mpr ⟨p,hp,rfl⟩,(e.mem _ _).mpr ht⟩
  have qp (i a : V.obj) :
      E.atPair Q (e.j i) (e.j a) ↔ ∃ p ∈ G, V.atPair p i a := by
    change E.mem (E.ordered (e.j i) (e.j a)) Q ↔ _
    rw [←e.ordered,qm]
    constructor
    · rintro ⟨p,hp,t,ht,l⟩
      refine ⟨p,hp,?_⟩
      change V.mem (V.ordered i a) p
      rwa [←e.inj _ _ l]
    · rintro ⟨p,hp,z⟩
      exact ⟨p,hp,_,z,rfl⟩
  have rr : E.Rel E.omega (e.j δ) Q (E.atPair Q) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z hz
    obtain ⟨p,hp,t,ht,rfl⟩ := (qm _).mp hz
    obtain ⟨n,hn,h⟩ := g.valid _ hp
    obtain ⟨i,a,hi,ha,rfl⟩ := h.1 _ ht
    exact ⟨e.j i,e.j a,e.natural ▸ (e.mem _ _).mpr (V.omega_ord.1 _ hn _ hi),(e.mem _ _).mpr ha,e.ordered _ _⟩
  refine ⟨(rr.map ?_).1,?_⟩
  · intro i hi
    rw [←e.natural] at hi
    obtain ⟨j,hj,rfl⟩ := (e.members _ _).mp hi
    obtain ⟨D,d,hd⟩ := levy_domain_dense V δ j a₀ hj ha₀
    obtain ⟨p,hp,pD⟩ := g.meets hd
    obtain ⟨a,ha,jp⟩ := ((d _).mp pD).2
    refine ⟨e.j a,(e.mem _ _).mpr ha,(qp _ _).mpr ⟨p,hp,jp⟩, ?_⟩
    intro b bh bp
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp bh
    obtain ⟨q,hq,bq⟩ := (qp _ _).mp bp
    obtain ⟨r,_,rp,rq⟩ := g.directed _ hp _ hq
    obtain ⟨n,_,hh⟩ := rp.1
    have u := map_at hh.map (rp.2.2 _ jp)
    have v := map_at hh.map (rq.2.2 _ bq)
    exact congrArg e.j (v.symm.trans u)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp ha
    obtain ⟨D,d,hd⟩ := levy_range_dense V δ b hb
    obtain ⟨p,hp,pD⟩ := g.meets hd
    obtain ⟨i,hi,h⟩ := ((d _).mp pD).2
    exact ⟨e.j i,e.natural ▸ (e.mem _ _).mpr hi,(qp _ _).mpr ⟨p,hp,h⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
