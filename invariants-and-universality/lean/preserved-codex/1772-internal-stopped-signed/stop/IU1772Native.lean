import IU1772Criteria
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

/-! Ground-only separation and indexed preorders. No genericity or power
absoluteness is used to construct either of the two forcing codes. -/

theorem spaceFrom (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M) (hd : D ∈ M) :
    Space M := by
  obtain ⟨Y,hY,hy⟩ := B.sep hd (.neg (.eq .arg .arg))
  have e : Y = ∅ := (eq_empty _).mpr fun a ha => ((hy a (down hY ha)).mp ha).2 rfl
  subst Y
  let P : InternalForcing M :=
    { down := down
      carrier := ∅
      orderCode := ∅
      carrier_mem := hY
      order_mem := hY
      order_sub := fun a ha => (notMem_empty a ha).elim
      refl := fun a => (notMem_empty _ a.property).elim
      trans := fun {_ _ _} h => (notMem_empty _ h).elim }
  exact ground_space P B

variable (W : Space M)

theorem rel_pair {F : ZFSet.{u} → ZFSet.{u} → Prop} :
    pair x y ∈ pairSep F H K ↔ x ∈ H ∧ y ∈ K ∧ F x y := by
  rw [mem_pairSep]
  constructor
  · rintro ⟨a,ha,b,hb,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨ha,hb,h⟩
  · exact fun h => ⟨_,h.1,_,h.2.1,rfl,h.2.2⟩

theorem rel_sub {F : ZFSet.{u} → ZFSet.{u} → Prop} :
    pairSep F H K ⊆ prod H K := by
  intro a ha
  obtain ⟨b,hb,c,hc,rfl,_⟩ := mem_pairSep.mp ha
  exact pair_mem_prod.mpr ⟨hb,hc⟩

include W in
theorem relation (hh : H ∈ M) (hk : K ∈ M) {v} (hv : Params M v)
    (F : ZFSet.{u} → ZFSet.{u} → Prop)
    (df : Test (root M v).more.more (fun w => F w.2.1 w.1)) :
    pairSep F H K ∈ M := by
  obtain ⟨Z,hZ,h⟩ := select W (W.prod hh hk) hv
    (((Test.pairIs W Slot.new.up Slot.new input.up.up).and df).ex.ex)
  suffices Z = pairSep F H K by exact this ▸ hZ
  apply ZFSet.ext
  intro a
  rw [h,mem_pairSep]
  change a ∈ prod H K ∧ (∃ b ∈ M, ∃ c ∈ M, a = pair b c ∧ F b c) ↔ _
  constructor
  · rintro ⟨hbc,b,_,c,_,rfl,hf⟩
    have t := pair_mem_prod.mp hbc
    exact ⟨_,t.1,_,t.2,rfl,hf⟩
  · rintro ⟨b,hb,c,hc,rfl,hf⟩
    exact ⟨pair_mem_prod.mpr ⟨hb,hc⟩,b,W.down hh hb,c,W.down hk hc,rfl,hf⟩

include W in
theorem singleton_mem (hx : x ∈ M) : ({x} : ZFSet.{u}) ∈ M := by
  have h := W.double hx hx
  rwa [pair_eq_singleton] at h

include W in
theorem diff_mem (hx : x ∈ M) (hy : y ∈ M) : x \ y ∈ M := by
  have h := two hx hy
  obtain ⟨d,hd,e⟩ := select W hx h (Test.mem input (parameter h 1)).not
  have eq : d = x \ y := ZFSet.ext fun _ => (e _).trans mem_sdiff.symm
  exact eq ▸ hd

include W in
theorem inter_mem (hx : x ∈ M) (hy : y ∈ M) : x ∩ y ∈ M := by
  have h := two hx hy
  obtain ⟨d,hd,e⟩ := select W hx h (Test.mem input (parameter h 1))
  have eq : d = x ∩ y := ZFSet.ext fun _ => (e _).trans mem_inter.symm
  exact eq ▸ hd

include W in
theorem empty_mem (hd : D ∈ M) : (∅ : ZFSet.{u}) ∈ M := by
  have h := diff_mem W hd hd
  have e : D \ D = ∅ := (eq_empty _).mpr fun _ t => (mem_sdiff.mp t).2 (mem_sdiff.mp t).1
  rwa [e] at h

section
variable {B : Type (u+1)} {c : Env M B} {a b d f g l : B → ZFSet.{u}}

include W in
def subTest (ha : Slot c a) (hb : Slot c b) :
    Test c (fun w => a w ⊆ b w) :=
  Test.every W ha (Test.mem Slot.new hb.up)

def AtLe (R i x y : ZFSet.{u}) := pair i (pair x y) ∈ R

include W in
def atTest (hr : Slot c l) (hi : Slot c d) (ha : Slot c a) (hb : Slot c b) :
    Test c (fun w => AtLe (l w) (d w) (a w) (b w)) := by
  apply ((Test.pairIs W ha.up hb.up Slot.new).and (Test.edge W hi.up Slot.new hr.up)).ex.iff_of
  intro w hw
  exact ⟨fun ⟨t,_,e,h⟩ => by dsimp only at e h; subst t; exact h,
    fun h => ⟨_,W.pairing (ha.inside hw) (hb.inside hw),rfl,h⟩⟩

def Valid (M D U A p : ZFSet.{u}) := p ∈ M ∧ IsFunc D U p ∧ p ⊆ A

def Point (D U R p q : ZFSet.{u}) :=
  ∀ i ∈ D, ∀ x ∈ U, ∀ y ∈ U, pair i x ∈ p → pair i y ∈ q → AtLe R i x y

include W in
def pointTest (hd : Slot c d) (hu : Slot c a) (hr : Slot c l) (hp : Slot c f) (hq : Slot c g) :
    Test c (fun w => Point (d w) (a w) (l w) (f w) (g w)) :=
  Test.every W hd (Test.every W hu.up (Test.every W hu.up.up
    ((Test.edge W Slot.new.up.up Slot.new.up hp.up.up.up).imp
    ((Test.edge W Slot.new.up.up Slot.new hq.up.up.up).imp
    (atTest W hr.up.up.up Slot.new.up.up Slot.new.up Slot.new)))))

end

/-- All laws are local to the given raw allowed relation and order bank. -/
structure Bank (M D U A R : ZFSet.{u}) : Prop where
  space : Space M
  dom : D ∈ M
  res : U ∈ M
  allowed : A ∈ M
  leBank : R ∈ M
  refl : ∀ {i x}, i ∈ D → x ∈ U → pair i x ∈ A → AtLe R i x x
  trans : ∀ {i x y z}, i ∈ D → x ∈ U → y ∈ U → z ∈ U →
    pair i x ∈ A → pair i y ∈ A → pair i z ∈ A →
    AtLe R i x y → AtLe R i y z → AtLe R i x z

def graphs (M D U A : ZFSet.{u}) :=
  ZFSet.sep (Valid M D U A) (powerset (prod D U))

theorem graph_iff : p ∈ graphs M D U A ↔ Valid M D U A p :=
  mem_sep.trans ⟨And.right,fun h => ⟨mem_powerset.mpr h.2.1.1,h⟩⟩

theorem Valid.valAt (hp : Valid M D U A p) (hi : i ∈ D) :
    ∃ x ∈ U, pair i x ∈ p := by
  obtain ⟨a,ha,_⟩ := hp.2.1.2 i hi
  exact ⟨a,(pair_mem_prod.mp (hp.2.1.1 ha)).2,ha⟩

namespace Bank
variable (b : Bank M D U A R)
include b

theorem narrow (hh : H ∈ M) (sub : H ⊆ D) : Bank M H U A R :=
  ⟨b.space,hh,b.res,b.allowed,b.leBank,fun hi => b.refl (sub hi),fun hi => b.trans (sub hi)⟩

theorem graphs_mem : graphs M D U A ∈ M := by
  obtain ⟨Z,hz,e⟩ := b.space.sequences b.dom b.res
  have h := two hz b.allowed
  obtain ⟨C,hc,k⟩ := select b.space hz h (subTest b.space input (parameter h 1))
  suffices C = graphs M D U A by exact this ▸ hc
  apply ZFSet.ext
  intro a
  rw [k,e,graph_iff]
  exact and_assoc

theorem order_mem : pairSep (Point D U R) (graphs M D U A) (graphs M D U A) ∈ M := by
  have h := (two b.res b.leBank).cons b.dom
  exact relation b.space b.graphs_mem b.graphs_mem h _ (pointTest b.space
    (parameter h 0).up.up (parameter h 1).up.up (parameter h 2).up.up Slot.new.up Slot.new)

theorem reflexive (hp : Valid M D U A p) : Point D U R p p := by
  intro i hi x hx y _ e f
  rw [(hp.2.1.2 i hi).unique f e]
  exact b.refl hi hx (hp.2.2 e)

theorem transitive (hp : Valid M D U A p) (hq : Valid M D U A q) (hr : Valid M D U A r)
    (pq : Point D U R p q) (qr : Point D U R q r) : Point D U R p r := by
  intro i hi x hx z hz e g
  obtain ⟨y,hy,f⟩ := hq.valAt hi
  exact b.trans hi hx hy hz (hp.2.2 e) (hq.2.2 f) (hr.2.2 g)
    (pq _ hi _ hx _ hy e f) (qr _ hi _ hy _ hz f g)

def forcing : InternalForcing M where
  down := b.space.down
  carrier := graphs M D U A
  orderCode := pairSep (Point D U R) (graphs M D U A) (graphs M D U A)
  carrier_mem := b.graphs_mem
  order_mem := b.order_mem
  order_sub := rel_sub
  refl p := rel_pair.mpr ⟨p.property,p.property,b.reflexive (graph_iff.mp p.property)⟩
  trans := by
    intro p q r h k
    exact rel_pair.mpr ⟨p.property,r.property,b.transitive (graph_iff.mp p.property)
      (graph_iff.mp q.property) (graph_iff.mp r.property) (rel_pair.mp h).2.2 (rel_pair.mp k).2.2⟩

theorem carrier_read : p ∈ b.forcing.carrier ↔ Valid M D U A p := graph_iff

theorem order_read : pair p q ∈ b.forcing.orderCode ↔
    Valid M D U A p ∧ Valid M D U A q ∧ Point D U R p q := by
  exact rel_pair.trans (and_congr graph_iff (and_congr graph_iff Iff.rfl))

theorem constant (hx : x ∈ U) (h : ∀ i ∈ D, pair i x ∈ A) :
    prod D {x} ∈ b.forcing.carrier := by
  refine b.carrier_read.mpr ⟨b.space.prod b.dom (singleton_mem b.space (b.space.down b.res hx)),
    ⟨?_,fun i hi => ⟨x,pair_mem_prod.mpr ⟨hi,mem_singleton.mpr rfl⟩,
      fun _ e => mem_singleton.mp (pair_mem_prod.mp e).2⟩⟩,?_⟩
  · intro a ha
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp ha
    exact pair_mem_prod.mpr ⟨hj,(mem_singleton.mp hy).symm ▸ hx⟩
  · intro a ha
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp ha
    rw [mem_singleton.mp hy]
    exact h j hj

end Bank

end MixedBV.Ground.Relative.Native
end
