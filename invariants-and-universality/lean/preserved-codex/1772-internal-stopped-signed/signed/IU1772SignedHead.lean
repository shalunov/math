import IU1772SignedRaw
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! First graphs, literal induced extension, and the true zero prefix.
The two components of a prefix are a preparation condition and a first
graph. The omitted entry set at this prefix is uniquely empty. -/

def split (M p : ZFSet.{u}) (φ : ZFSet.{u} → ZFSet.{u} → Prop) :=
  ∃ a ∈ M, ∃ b ∈ M, p = pair a b ∧ φ a b

theorem split_iff {φ : ZFSet.{u} → ZFSet.{u} → Prop} :
    split M (pair a b) φ ↔ a ∈ M ∧ b ∈ M ∧ φ a b := by
  constructor
  · rintro ⟨x,hx,y,hy,k,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    exact ⟨hx,hy,h⟩
  · exact fun ⟨hx,hy,h⟩ => ⟨_,hx,_,hy,rfl,h⟩

def Graph (X F : ZFSet.{u}) :=
  F ⊆ prod X X ∧ (∀ x ∈ X, pair x x ∈ F) ∧
  ∀ x ∈ X, ∀ y ∈ X, pair x y ∈ F → pair y x ∈ F

def Induced (a f b g : ZFSet.{u}) :=
  b ⊆ a ∧ ∀ x ∈ b, ∀ y ∈ b, pair x y ∈ f ↔ pair x y ∈ g

def ComparePairs (M p q : ZFSet.{u})
    (φ : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) :=
  split M p fun a f => split M q (φ a f)

theorem cmp_iff {φ : Four.{u}} (ha : a ∈ M) (hf : f ∈ M) (hb : b ∈ M) (hg : g ∈ M) :
    ComparePairs M (pair a f) (pair b g) φ ↔ φ a f b g := by
  unfold ComparePairs
  rw [split_iff,split_iff,and_iff_right ha,and_iff_right hf,and_iff_right hb,and_iff_right hg]

section
variable {B : Type (u+1)} {ctx : Env M B} {d l m s : B → ZFSet.{u}} (W : Space M)
include W

def splitTest (hp : Slot ctx d) (φ : B → ZFSet.{u} → ZFSet.{u} → Prop)
    (h : Test ctx.more.more (fun z => φ z.2.2 z.2.1 z.1)) :
    Test ctx (fun v => split M (d v) (φ v)) :=
  ((Test.pairIs W Slot.new.up Slot.new hp.up.up).and h).ex.ex

def cmpTest (hp : Slot ctx d) (hq : Slot ctx l) (φ : B → Four.{u})
    (h : Test ctx.more.more.more.more
      (fun z => φ z.2.2.2.2 z.2.2.2.1 z.2.2.1 z.2.1 z.1)) :
    Test ctx (fun v => ComparePairs M (d v) (l v) (φ v)) :=
  splitTest W hp (fun v a f => split M (l v) (φ v a f))
    (splitTest W hq.up.up (fun v => φ v.2.2 v.2.1 v.1) h)

def graphTest (ha : Slot ctx d) (hf : Slot ctx l) :
    Test ctx (fun v => Graph (d v) (l v)) :=
  (Test.every W hf (Test.prod W ha.up ha.up Slot.new)).and
    ((Test.every W ha (Test.edge W Slot.new Slot.new hf.up)).and
      (Test.every W ha (Test.every W ha.up
        ((Test.edge W Slot.new.up Slot.new hf.up.up).imp (Test.edge W Slot.new Slot.new.up hf.up.up)))))

def inducedTest (ha : Slot ctx d) (hf : Slot ctx l) (hb : Slot ctx m) (hg : Slot ctx s) :
    Test ctx (fun v => Induced (d v) (l v) (m v) (s v)) :=
  (subTest W hb ha).and (Test.every W hb (Test.every W hb.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).iff (Test.edge W Slot.new.up Slot.new hg.up.up))))

end

def internal (W : Space M) (hc : C ∈ M) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (ho : pairSep R C C ∈ M) (refl : ∀ x ∈ C, R x x)
    (tr : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, R x y → R y z → R x z) : InternalForcing M where
  down := W.down
  carrier := C
  orderCode := pairSep R C C
  carrier_mem := hc
  order_mem := ho
  order_sub := rel_sub
  refl x := rel_pair.mpr ⟨x.property,x.property,refl _ x.property⟩
  trans := by
    intro x y z h k
    exact rel_pair.mpr ⟨x.property,z.property,tr _ x.property _ y.property _ z.property
      (rel_pair.mp h).2.2 (rel_pair.mp k).2.2⟩

variable (W : Space M) (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y)
def first (M n t Y : ZFSet.{u}) := pairSep Graph (Short M n t) Y
def graphLe (M p q : ZFSet.{u}) := ComparePairs M p q Induced

include W hn ht hy in
theorem first_mem : first M n t Y ∈ M :=
  relation W (short_mem W hn ht) hy.1 (two hn ht) _ (graphTest W Slot.new.up Slot.new)

include hy in
theorem first_iff : pair a f ∈ first M n t Y ↔
    a ⊆ t ∧ a ∈ M ∧ SmallIn M n a ∧ f ∈ M ∧ Graph a f := by
  refine rel_pair.trans ?_
  rw [short_iff,hy.2]
  constructor
  · exact fun ⟨⟨l,h,s⟩,⟨m,_⟩,g⟩ => ⟨l,h,s,m,g⟩
  · rintro ⟨l,h,s,m,g⟩
    refine ⟨⟨l,h,s⟩,⟨m,?_⟩,g⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (g.1 hz)
    exact pair_mem_prod.mpr ⟨l hx,l hy⟩

def firstOrder (hn : n ∈ M) (ht : t ∈ M) (hy : Pow M (prod t t) Y) : InternalForcing M := by
  have c := first_mem W hn ht hy
  refine internal W c (graphLe M) (relation W c c (two hn ht) _
    (cmpTest W Slot.new.up Slot.new (fun _ => Induced)
      (inducedTest W Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new))) ?_ ?_
  · intro z hz
    obtain ⟨a,ha,f,hf,rfl,_⟩ := mem_pairSep.mp hz
    have m := (short_iff.mp ha).2.1
    have l := W.down hy.1 hf
    exact (cmp_iff m l m l).mpr ⟨fun _ h => h,fun _ _ _ _ => Iff.rfl⟩
  · intro x _ y _ z _ h k
    obtain ⟨a,ha,f,hf,rfl,b,hb,g,hg,rfl,u,v⟩ := h
    obtain ⟨_,_,c,hc,r,hr,rfl,l,m⟩ := split_iff.mp k
    exact (cmp_iff ha hf hc hr).mpr ⟨fun _ e => u (l e),
      fun i hi j hj => (v i (l hi) j (l hj)).trans (m i hi j hj)⟩

def tandem (M O R p q : ZFSet.{u}) :=
  ComparePairs M p q fun a f b g => pair a b ∈ O ∧ pair f g ∈ R

def together (P Q : InternalForcing M) : InternalForcing M := by
  have c := W.prod P.carrier_mem Q.carrier_mem
  have v := two P.order_mem Q.order_mem
  refine internal W c (tandem M P.orderCode Q.orderCode)
    (relation W c c v _ (cmpTest W Slot.new.up Slot.new
      (fun _ a f b g => pair a b ∈ P.orderCode ∧ pair f g ∈ Q.orderCode)
      ((Test.edge W Slot.new.up.up.up Slot.new.up (parameter v 0).up.up.up.up.up.up).and
        (Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up.up.up.up)))) ?_ ?_
  · intro z hz
    obtain ⟨a,ha,f,hf,rfl⟩ := mem_prod.mp hz
    have m := W.down P.carrier_mem ha
    have l := W.down Q.carrier_mem hf
    exact (cmp_iff m l m l).mpr ⟨P.refl ⟨_,ha⟩,Q.refl ⟨_,hf⟩⟩
  · intro x hx y hy z hz h k
    obtain ⟨a,ha,f,hf,rfl⟩ := mem_prod.mp hx
    obtain ⟨b,hb,g,hg,rfl⟩ := mem_prod.mp hy
    obtain ⟨c,hc,l,hl,rfl⟩ := mem_prod.mp hz
    have m := W.down P.carrier_mem ha
    have n := W.down Q.carrier_mem hf
    have s := W.down P.carrier_mem hc
    have t := W.down Q.carrier_mem hl
    obtain ⟨u,v⟩ := (cmp_iff m n (W.down P.carrier_mem hb) (W.down Q.carrier_mem hg)).mp h
    obtain ⟨w,r⟩ := (cmp_iff (W.down P.carrier_mem hb) (W.down Q.carrier_mem hg) s t).mp k
    exact (cmp_iff m n s t).mpr
      ⟨P.trans (p := ⟨a,ha⟩) (q := ⟨b,hb⟩) (r := ⟨c,hc⟩) u w,
       Q.trans (p := ⟨f,hf⟩) (q := ⟨g,hg⟩) (r := ⟨l,hl⟩) v r⟩

theorem together_le (P Q : InternalForcing M) (ha : a ∈ P.carrier) (hf : f ∈ Q.carrier)
    (hb : b ∈ P.carrier) (hg : g ∈ Q.carrier) :
    pair (pair a f) (pair b g) ∈ (together W P Q).orderCode ↔
    pair a b ∈ P.orderCode ∧ pair f g ∈ Q.orderCode :=
  rel_pair.trans ((and_iff_right (pair_mem_prod.mpr ⟨ha,hf⟩)).trans
    ((and_iff_right (pair_mem_prod.mpr ⟨hb,hg⟩)).trans
      (cmp_iff (W.down P.carrier_mem ha) (W.down Q.carrier_mem hf)
        (W.down P.carrier_mem hb) (W.down Q.carrier_mem hg))))

end MixedBV.Ground.Relative.Native.Signed
end
