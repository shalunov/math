import IU1772Native
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}

/-! A ground cut, including the empty and full cuts. Both directions of
the product isomorphism are graphs that belong to the original ground. -/

def part (H U p : ZFSet.{u}) := p ∩ prod H U

theorem part_pair : pair i x ∈ part H U p ↔ pair i x ∈ p ∧ i ∈ H ∧ x ∈ U :=
  mem_inter.trans (and_congr_right fun _ => pair_mem_prod)

theorem Valid.part_mem (hp : Valid M D U A p) (W : Space M) (hu : U ∈ M)
    (hh : H ∈ M) (hs : H ⊆ D) : Valid M H U A (part H U p) := by
  refine ⟨inter_mem W hp.1 (W.prod hh hu),⟨fun _ h => (mem_inter.mp h).2,?_⟩,
    fun _ h => hp.2.2 (mem_inter.mp h).1⟩
  intro i hi
  obtain ⟨a,ha,e⟩ := hp.valAt (hs hi)
  exact ⟨a,part_pair.mpr ⟨e,hi,ha⟩,fun _ k => (hp.2.1.2 i (hs hi)).unique (part_pair.mp k).1 e⟩

theorem either_side (hs : H ⊆ D) : i ∈ D ↔ i ∈ H ∨ i ∈ D \ H :=
  ⟨fun hi => (Classical.em (i ∈ H)).imp_right fun h => mem_sdiff.mpr ⟨hi,h⟩,
    fun h => h.elim (fun k => hs k) fun k => (mem_sdiff.mp k).1⟩

theorem Valid.partition (hp : Valid M D U A p) (hs : H ⊆ D) :
    part H U p ∪ part (D \ H) U p = p := by
  apply ZFSet.ext
  intro t
  rw [mem_union]
  refine ⟨fun h => h.elim (fun e => (mem_inter.mp e).1) fun e => (mem_inter.mp e).1,?_⟩
  intro h
  obtain ⟨j,hj,a,ha,rfl⟩ := mem_prod.mp (hp.2.1.1 h)
  exact ((either_side hs).mp hj).imp (fun k => part_pair.mpr ⟨h,k,ha⟩)
    fun k => part_pair.mpr ⟨h,k,ha⟩

theorem glue_left (hp : Valid M H U A p) (hq : Valid M (D \ H) U A q) :
    part H U (p ∪ q) = p := by
  apply ZFSet.ext
  intro t
  rw [part,mem_inter,mem_union]
  refine ⟨?_,fun h => ⟨.inl h,hp.2.1.1 h⟩⟩
  rintro ⟨h|h,k⟩
  · exact h
  · obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp k
    exact ((mem_sdiff.mp (pair_mem_prod.mp (hq.2.1.1 h)).1).2 hi).elim

theorem glue_right (hp : Valid M H U A p) (hq : Valid M (D \ H) U A q) :
    part (D \ H) U (p ∪ q) = q := by
  apply ZFSet.ext
  intro t
  rw [part,mem_inter,mem_union]
  refine ⟨?_,fun h => ⟨.inr h,hq.2.1.1 h⟩⟩
  rintro ⟨h|h,k⟩
  · obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp k
    exact ((mem_sdiff.mp hi).2 (pair_mem_prod.mp (hp.2.1.1 h)).1).elim
  · exact h

theorem glue (W : Space M) (hs : H ⊆ D) (hp : Valid M H U A p)
    (hq : Valid M (D \ H) U A q) : Valid M D U A (p ∪ q) := by
  have sub : p ∪ q ⊆ prod D U := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨j,hj,a,ha,rfl⟩ := mem_prod.mp (hp.2.1.1 h)
      exact pair_mem_prod.mpr ⟨hs hj,ha⟩
    · obtain ⟨j,hj,a,ha,rfl⟩ := mem_prod.mp (hq.2.1.1 h)
      exact pair_mem_prod.mpr ⟨(mem_sdiff.mp hj).1,ha⟩
  refine ⟨W.union hp.1 hq.1,⟨sub,?_⟩,fun _ e =>
    (mem_union.mp e).elim (fun h => hp.2.2 h) (fun h => hq.2.2 h)⟩
  intro i hi
  rcases (either_side hs).mp hi with a|a
  · obtain ⟨x,hx,k⟩ := hp.2.1.2 i a
    refine ⟨x,mem_union.mpr (.inl hx),fun y hy => k y ?_⟩
    rw [← glue_left hp hq]
    exact part_pair.mpr ⟨hy,a,(pair_mem_prod.mp (sub hy)).2⟩
  · obtain ⟨x,hx,k⟩ := hq.2.1.2 i a
    refine ⟨x,mem_union.mpr (.inr hx),fun y hy => k y ?_⟩
    rw [← glue_right hp hq]
    exact part_pair.mpr ⟨hy,a,(pair_mem_prod.mp (sub hy)).2⟩

theorem Point.restrict (h : Point D U R p q) (hs : H ⊆ D) :
    Point H U R (part H U p) (part H U q) :=
  fun _ hi _ hx _ hy a b => h _ (hs hi) _ hx _ hy (part_pair.mp a).1 (part_pair.mp b).1

theorem split_order (hs : H ⊆ D) :
    Point D U R p q ↔ Point H U R (part H U p) (part H U q) ∧
    Point (D \ H) U R (part (D \ H) U p) (part (D \ H) U q) := by
  refine ⟨fun h => ⟨h.restrict hs,h.restrict (fun _ t => (mem_sdiff.mp t).1)⟩,?_⟩
  rintro ⟨l,r⟩ i hi x hx y hy e f
  rcases (either_side hs).mp hi with h|h
  · exact l _ h _ hx _ hy (part_pair.mpr ⟨e,h,hx⟩) (part_pair.mpr ⟨f,h,hy⟩)
  · exact r _ h _ hx _ hy (part_pair.mpr ⟨e,h,hx⟩) (part_pair.mpr ⟨f,h,hy⟩)

def Join (M p t : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, t = pair x y ∧ p = x ∪ y

theorem join_pair (hx : x ∈ M) (hy : y ∈ M) : Join M p (pair x y) ↔ p = x ∪ y := by
  refine ⟨?_,fun e => ⟨x,hx,y,hy,rfl,e⟩⟩
  rintro ⟨a,_,b,_,e,h⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact h

section
variable {B : Type (u+1)} {c : Env M B} {a b f : B → ZFSet.{u}} (W : Space M)

include W in
def unionTest (hp : Slot c f) (hx : Slot c a) (hy : Slot c b) :
    Test c (fun w => f w = a w ∪ b w) := by
  apply ((Test.every W hp ((Test.mem Slot.new hx.up).or (Test.mem Slot.new hy.up))).and
    ((subTest W hx hp).and (subTest W hy hp))).iff_of
  intro w _
  constructor
  · rintro ⟨h,l,r⟩
    exact ZFSet.ext fun _ => Iff.trans ⟨h _,fun t => t.elim
      (fun e => l e) fun e => r e⟩ mem_union.symm
  · intro e
    rw [e]
    exact ⟨fun _ => mem_union.mp,fun _ h => mem_union.mpr (.inl h),fun _ h => mem_union.mpr (.inr h)⟩

include W in
def joinTest (hp : Slot c f) (ht : Slot c a) :
    Test c (fun w => Join M (f w) (a w)) :=
  ((Test.pairIs W Slot.new.up Slot.new ht.up.up).and
    (unionTest W hp.up.up Slot.new.up Slot.new)).ex.ex

end

/-- Subtype elements use the original code as their value, without numbering. -/
structure Node (P : InternalForcing M) where
  cond : P.Conditions

instance {P : InternalForcing M} : Preorder (Node P) where
  le p q := P.le p.cond q.cond
  le_refl p := P.refl p.cond
  le_trans p q r h k := P.trans (p := p.cond) (q := q.cond) (r := r.cond) h k

namespace Bank
variable (b : Bank M D U A R) (hh : H ∈ M) (hs : H ⊆ D)
include b


def left (hh : H ∈ M) (hs : H ⊆ D) := (b.narrow hh hs).forcing
def right (hh : H ∈ M) := (b.narrow (diff_mem b.space b.dom hh)
  (fun _ h => (mem_sdiff.mp h).1)).forcing

theorem node_le {p q : Node b.forcing} :
    p ≤ q ↔ Point D U R p.cond.val q.cond.val :=
  ⟨fun h => (rel_pair.mp h).2.2,fun h => rel_pair.mpr ⟨p.cond.property,q.cond.property,h⟩⟩

def factor (hh : H ∈ M) (hs : H ⊆ D) :
    Node b.forcing ≃o Node (b.left hh hs) × Node (b.right hh) where
  toFun p := (⟨⟨_,graph_iff.mpr ((graph_iff.mp p.cond.property).part_mem b.space b.res hh hs)⟩⟩,
    ⟨⟨_,graph_iff.mpr ((graph_iff.mp p.cond.property).part_mem b.space b.res
      (diff_mem b.space b.dom hh) (fun _ h => (mem_sdiff.mp h).1))⟩⟩)
  invFun t := ⟨⟨_,graph_iff.mpr (glue b.space hs (graph_iff.mp t.1.cond.property)
    (graph_iff.mp t.2.cond.property))⟩⟩
  left_inv := by
    rintro ⟨p⟩
    exact congrArg Node.mk (Subtype.ext ((graph_iff.mp p.property).partition hs))
  right_inv := by
    rintro ⟨⟨p⟩,⟨q⟩⟩
    have l := graph_iff.mp p.property
    have r := graph_iff.mp q.property
    exact Prod.ext (congrArg Node.mk (Subtype.ext (glue_left l r)))
      (congrArg Node.mk (Subtype.ext (glue_right l r)))
  map_rel_iff' := by
    intro p q
    have l := b.narrow hh hs
    have r := b.narrow (diff_mem b.space b.dom hh) (fun _ h => (mem_sdiff.mp h).1)
    exact (and_congr l.node_le r.node_le).trans ((split_order hs).symm.trans b.node_le.symm)

include hh hs in
theorem factor_codes :
    let C := b.forcing.carrier
    let X := (b.left hh hs).carrier
    let Y := (b.right hh).carrier
    pairSep (Join M) C (prod X Y) ∈ M ∧ pairSep (fun t p => Join M p t) (prod X Y) C ∈ M ∧
    ∀ p ∈ C, ∀ x ∈ X, ∀ y ∈ Y,
      (pair p (pair x y) ∈ pairSep (Join M) C (prod X Y) ↔
        x = part H U p ∧ y = part (D \ H) U p) ∧
      (pair (pair x y) p ∈ pairSep (fun t p => Join M p t) (prod X Y) C ↔ p = x ∪ y) := by
  have m := b.space.prod (b.left hh hs).carrier_mem (b.right hh).carrier_mem
  have v := two b.dom b.res
  refine ⟨relation b.space b.graphs_mem m v _ (joinTest b.space Slot.new.up Slot.new),
    relation b.space m b.graphs_mem v _ (joinTest b.space Slot.new Slot.new.up),?_⟩
  intro p hp x hx y hy
  have l := graph_iff.mp hx
  have r := graph_iff.mp hy
  have h := pair_mem_prod.mpr ⟨hx,hy⟩
  have e := join_pair (p := p) l.1 r.1
  refine ⟨?_,rel_pair.trans ⟨fun k => e.mp k.2.2,fun k => ⟨h,hp,e.mpr k⟩⟩⟩
  rw [rel_pair]
  constructor
  · intro k
    rw [e.mp k.2.2]
    exact ⟨(glue_left l r).symm,(glue_right l r).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨hp,h,e.mpr ((graph_iff.mp hp).partition hs).symm⟩

end Bank

end MixedBV.Ground.Relative.Native
end
