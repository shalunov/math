import IU1643Collapse

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL
variable {D : Book} {M : Set V} {G : Set P}
variable (g : Ground D M G)

include g in
theorem components {x y : V} (h : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  let φ := ex (ex (.eq (opair (.v 1) (.v 0)) (.v 2)))
  have a : sat (envOf [ZFSet.pair x y]) φ := (sat_ex ..).mpr ⟨x,(sat_ex ..).mpr ⟨y,rfl⟩⟩
  have b := (g.elementary.truth _ (by simp [elem,h]) _).mpr a
  by_contra no
  apply b
  intro u hu k
  apply k
  intro w hw e
  change ZFSet.pair u w = ZFSet.pair x y at e
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
  exact no ⟨hu,hw⟩

abbrev carrierM (M : Set V) := πM M (codes Set.univ)
abbrev cp (M : Set V) (p : P) := πM M (encode P p)
def cond (p : P) (hp : p ∈ GroundP M) : ↥(carrierM M) :=
  ⟨cp M p,(mem_π M _ _).mpr ⟨_,hp,(mem_codes ..).mpr (Set.mem_univ _),rfl⟩⟩

theorem represent (x : ↥(carrierM M)) : ∃ p, ∃ hp : p ∈ GroundP M, cond p hp = x := by
  obtain ⟨z,hz,t,e⟩ := (mem_π M _ _).mp x.property
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp t
  exact ⟨a.val,hz,Subtype.ext e⟩

include g in
theorem order_iff {p q : P} (hp : p ∈ GroundP M) (hq : q ∈ GroundP M) :
    ZFSet.pair (cp M p) (cp M q) ∈ πM M (orderCode D) ↔ Ext D ⊤ p q := by
  unfold cp
  rw [← π_pair g hp hq,π_mem g (pair_in g hp hq),mem_order]

def internal : IUActualGroundForcing.InternalForcing (world g) where
  down := world_down g
  carrier := carrierM M
  orderCode := πM M (orderCode D)
  carrier_mem := π_world g g.conditions
  order_mem := π_world g g.relation
  order_sub := by
    intro z hz
    obtain ⟨x,hx,w,rfl⟩ := (mem_π M _ _).mp hz
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp w
    obtain ⟨u,v⟩ := components g hx
    rw [π_pair g u v,ZFSet.pair_mem_prod]
    exact ⟨(cond a.val.1 u).property,(cond a.val.2 v).property⟩
  refl := by
    intro x
    obtain ⟨p,hp,rfl⟩ := represent x
    exact (order_iff g hp hp).mpr (refl ..)
  trans := by
    intro x y z
    obtain ⟨p,hp,rfl⟩ := represent x
    obtain ⟨q,hq,rfl⟩ := represent y
    obtain ⟨r,hr,rfl⟩ := represent z
    exact fun a b => (order_iff g hp hr).mpr
      (trans ((order_iff g hp hq).mp a) ((order_iff g hq hr).mp b))

def filterM : Set (internal g).Conditions := {x | ∃ p ∈ G, cp M p = x.val}

theorem filter_iff {p : P} (hp : p ∈ GroundP M) : cond p hp ∈ filterM g ↔ p ∈ G := by
  constructor
  · rintro ⟨q,hq,e⟩
    have eq := (encode P).injective (π_inj g (g.generic.sub hq) hp e)
    exact eq ▸ hq
  · exact fun h => ⟨_,h,rfl⟩

theorem genericM : IUActualGroundForcing.Generic (internal g) (filterM g) := by
  constructor
  · obtain ⟨p,hp⟩ := g.generic.nonempty
    exact ⟨_,(filter_iff g (g.generic.sub hp)).mpr hp⟩
  · intro x y
    obtain ⟨p,hp,rfl⟩ := represent x
    obtain ⟨q,hq,rfl⟩ := represent y
    intro a b
    obtain ⟨r,hr,u,v⟩ := g.generic.directed p ((filter_iff g hp).mp a) q ((filter_iff g hq).mp b)
    have t := g.generic.sub hr
    exact ⟨_,(filter_iff g t).mpr hr,(order_iff g t hp).mpr u,(order_iff g t hq).mpr v⟩
  · intro x y
    obtain ⟨p,hp,rfl⟩ := represent x
    obtain ⟨q,hq,rfl⟩ := represent y
    intro a b
    exact (filter_iff g hq).mpr (g.generic.weaker _ ((filter_iff g hp).mp a)
      _ hq ((order_iff g hp hq).mp b))
  · intro d hd _ dense
    obtain ⟨s,hs,rfl⟩ := (mem_world g d).mp hd
    have h (p : P) (hp : p ∈ GroundP M) : ∃ q ∈ GroundP M, Ext D ⊤ q p ∧ encode P q ∈ s := by
      obtain ⟨y,a,b⟩ := dense (cond p hp)
      obtain ⟨q,hq,rfl⟩ := represent y
      exact ⟨q,hq,(order_iff g hq hp).mp a,(π_mem g hq _).mp b⟩
    obtain ⟨p,hp,w⟩ := g.generic.meet _ hs h
    have t := g.generic.sub hp
    exact ⟨_,(filter_iff g t).mpr hp,(π_mem g t _).mpr w⟩

def extensionM := IUActualGroundForcing.extension (internal g) (filterM g)

theorem transitive_extension {x y : V} (hy : y ∈ extensionM g) (hx : x ∈ y) :
    x ∈ extensionM g := IUActualGroundForcing.extension_transitive (internal g) (filterM g) hy hx

end
end InvariantsUniversality.FixedMoving.Iteration
