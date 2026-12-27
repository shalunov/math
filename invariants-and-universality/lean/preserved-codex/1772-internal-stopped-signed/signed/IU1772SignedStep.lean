import IU1772SignedGates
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

/-! One actual successor on a previously constructed prefix. The input
matrices are taken on P. No post-successor conditions occur in any test. -/

def Legal (C O M U F H t j p f : ZFSet.{u}) :=
  ∀ a ∈ letters t, pair j a ∈ f →
    One M C O U t p a ∧ ∀ b ∈ letters t, pair j b ∈ f → Two M C O F H t p a b

def StepLe (M O p q : ZFSet.{u}) :=
  ComparePairs M p q fun a f b g => pair a b ∈ O ∧ g ⊆ f

def support (M n t j : ZFSet.{u}) := Short M n (entries {j} t)

def succSet (M C O n t j U F H : ZFSet.{u}) :=
  pairSep (Legal C O M U F H t j) C (support M n t j)

variable {P : InternalForcing M}

theorem Legal.lower {p q : P.Conditions} (le : P.le q p)
    (h : Legal P.carrier P.orderCode M U F H t j p.val f) :
    Legal P.carrier P.orderCode M U F H t j q.val f :=
  fun a ha e => ⟨one_mono le (h a ha e).1,
    fun b hb k => two_mono le ((h a ha e).2 b hb k)⟩

theorem Legal.shrink (sub : g ⊆ f) (h : Legal C O M U F H t j p f) :
    Legal C O M U F H t j p g :=
  fun a ha e => ⟨(h a ha (sub e)).1,fun b hb k => (h a ha (sub e)).2 b hb (sub k)⟩

theorem Legal.cut (h : Legal C O M U F H t j p f) :
    Legal C O M U F H t j p (trim i t f) := h.shrink (fun _ e => (mem_inter.mp e).1)

theorem legal_outside (ht : t ∈ M) (hz : z ∈ M) :
    Legal C O M U F H t j p {pair j (outside t z)} := by
  intro a _ e
  have l := (pair_inj.mp (mem_singleton.mp e)).2
  rw [l]
  refine ⟨outside_ok ht hz,?_⟩
  intro b _ k
  rw [(pair_inj.mp (mem_singleton.mp k)).2]
  exact outside_pair ht hz hz

variable (W : Space M)
section
variable {B : Type (u+1)} {ctx : Env M B} {s l d h u' v' m r' a' b' : B → ZFSet.{u}}
include W

def legalTest (hc : Slot ctx s) (ho : Slot ctx l) (hu : Slot ctx d) (hf : Slot ctx h)
    (hh : Slot ctx u') (ht : Slot ctx v') (hj : Slot ctx m) (ha : Slot ctx r')
    (hp : Slot ctx a') (he : Slot ctx b') :
    Test ctx (fun v => ∀ a ∈ r' v, pair (m v) a ∈ b' v →
      One M (s v) (l v) (d v) (v' v) (a' v) a ∧ ∀ b ∈ r' v, pair (m v) b ∈ b' v →
        Two M (s v) (l v) (h v) (u' v) (v' v) (a' v) a b) :=
  Test.every W ha ((Test.edge W hj.up Slot.new he.up).imp
    ((oneTest W hc.up ho.up hu.up ht.up hp.up Slot.new).and
      (Test.every W ha.up ((Test.edge W hj.up.up Slot.new he.up.up).imp
        (twoTest W hc.up.up ho.up.up hf.up.up hh.up.up ht.up.up hp.up.up Slot.new.up Slot.new)))))

theorem support_mem (hn : n ∈ M) (ht : t ∈ M) (hj : j ∈ M) : support M n t j ∈ M :=
  short_mem W hn (W.prod (singleton_mem W hj) (letters_mem W ht))

end

/-- Raw parameters only. The matrices need not be legal, total or downward
closed for the successor construction. Such properties must be proved at
the point where particular inputs are scheduled. -/
structure Inputs (P : InternalForcing M) (n t j U F H : ZFSet.{u}) : Prop where
  space : Space M
  small : n ∈ M
  vertices : t ∈ M
  index : j ∈ M
  window : U ∈ M
  guest : F ∈ M
  host : H ∈ M

namespace Inputs
variable (d : Inputs P n t j U F H)
include d

theorem inside : succSet M P.carrier P.orderCode n t j U F H ∈ M := by
  have v := ((((((two P.carrier_mem P.order_mem).cons d.window).cons d.guest).cons d.host).cons
    d.vertices).cons d.index).cons (letters_mem d.space d.vertices)
  exact relation d.space P.carrier_mem (support_mem d.space d.small d.vertices d.index) v _
    (legalTest d.space (parameter v 6).up.up (parameter v 7).up.up (parameter v 5).up.up
      (parameter v 4).up.up (parameter v 3).up.up (parameter v 2).up.up
      (parameter v 1).up.up (parameter v 0).up.up Slot.new.up Slot.new)

def next : InternalForcing M := by
  have W := d.space
  have v := two P.order_mem P.carrier_mem
  have hm := support_mem W d.small d.vertices d.index
  refine internal W d.inside (StepLe M P.orderCode)
    (relation W d.inside d.inside v _ (cmpTest W Slot.new.up Slot.new
      (fun _ a f b g => pair a b ∈ P.orderCode ∧ g ⊆ f)
      ((Test.edge W Slot.new.up.up.up Slot.new.up (parameter v 0).up.up.up.up.up.up).and
        (subTest W Slot.new Slot.new.up.up)))) ?_ ?_
  · intro z hz
    obtain ⟨x,hx,f,hf,rfl,_⟩ := mem_pairSep.mp hz
    have a := W.down P.carrier_mem hx
    have b := W.down hm hf
    exact (cmp_iff a b a b).mpr ⟨P.refl ⟨_,hx⟩,fun _ h => h⟩
  · intro x hx y hy z hz h k
    obtain ⟨a,ha,f,hf,rfl,_⟩ := mem_pairSep.mp hx
    obtain ⟨b,hb,g,hg,rfl,_⟩ := mem_pairSep.mp hy
    obtain ⟨c,hc,l,hl,rfl,_⟩ := mem_pairSep.mp hz
    have i := W.down P.carrier_mem ha
    have o := W.down P.carrier_mem hb
    have s := W.down P.carrier_mem hc
    obtain ⟨u,v⟩ := (cmp_iff i (W.down hm hf) o (W.down hm hg)).mp h
    obtain ⟨w,r⟩ := (cmp_iff o (W.down hm hg) s (W.down hm hl)).mp k
    exact (cmp_iff i (W.down hm hf) s (W.down hm hl)).mpr
      ⟨P.trans (p := ⟨_,ha⟩) (q := ⟨_,hb⟩) (r := ⟨_,hc⟩) u w,fun _ h => v (r h)⟩

theorem carrier :
    pair p f ∈ d.next.carrier ↔ p ∈ P.carrier ∧ f ∈ support M n t j ∧
      Legal P.carrier P.orderCode M U F H t j p f := rel_pair

theorem order (hp : pair p f ∈ d.next.carrier) (hq : pair q g ∈ d.next.carrier) :
    pair (pair p f) (pair q g) ∈ d.next.orderCode ↔ pair p q ∈ P.orderCode ∧ g ⊆ f := by
  obtain ⟨a,b,_⟩ := d.carrier.mp hp
  obtain ⟨c,e,_⟩ := d.carrier.mp hq
  have m := support_mem d.space d.small d.vertices d.index
  exact rel_pair.trans ((and_iff_right hp).trans ((and_iff_right hq).trans
    (cmp_iff (P.down P.carrier_mem a) (P.down m b) (P.down P.carrier_mem c) (P.down m e))))

theorem lift_prefix (hp : pair p f ∈ d.next.carrier) (hq : q ∈ P.carrier)
    (l : pair q p ∈ P.orderCode) : pair q f ∈ d.next.carrier ∧
      pair (pair q f) (pair p f) ∈ d.next.orderCode := by
  obtain ⟨a,b,k⟩ := d.carrier.mp hp
  have e := d.carrier.mpr ⟨hq,b,Legal.lower (P := P) (p := ⟨p,a⟩) (q := ⟨q,hq⟩) l k⟩
  exact ⟨e,(d.order e hp).mpr ⟨l,fun _ h => h⟩⟩

theorem strict (hD : D ∈ M) (ho : OrdinalSet D) (dn : D ∈ n) (hi : i ∈ D)
    (hp : p ∈ P.carrier) (hz : z ∈ t) :
    let a := pair p ∅
    let b := pair p {pair j (outside t z)}
    a ∈ d.next.carrier ∧ b ∈ d.next.carrier ∧ pair b a ∈ d.next.orderCode ∧
      pair a b ∉ d.next.orderCode := by
  have W := d.space
  have m := empty_mem W hD
  have hj := d.index
  have v := W.down d.vertices hz
  have x := W.pairing hj (W.pairing d.vertices v)
  have a : pair p ∅ ∈ d.next.carrier := d.carrier.mpr
    ⟨hp,short_iff.mpr ⟨fun _ e => (notMem_empty _ e).elim,m,SmallIn.empty m ho dn⟩,
      fun _ _ e => (notMem_empty _ e).elim⟩
  have s : SmallIn M n {pair j (outside t z)} := by
    have y := W.down hD hi
    refine ⟨D,dn,ho,_,singleton_mem W (W.pairing x y),⟨?_,?_⟩,?_⟩
    · intro a e
      rw [mem_singleton.mp e]
      exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,hi⟩
    · intro a e
      rw [mem_singleton.mp e]
      exact ⟨i,mem_singleton.mpr rfl,fun _ l => (pair_inj.mp (mem_singleton.mp l)).2⟩
    · exact fun _ _ _ k l => (pair_inj.mp ((mem_singleton.mp k).trans (mem_singleton.mp l).symm)).1
  have b : pair p {pair j (outside t z)} ∈ d.next.carrier := by
    refine d.carrier.mpr ⟨hp,short_iff.mpr ⟨?_,singleton_mem W x,s⟩,legal_outside d.vertices v⟩
    intro w h
    rw [mem_singleton.mp h]
    exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,shapes.mpr (.inr ⟨z,hz,rfl⟩)⟩
  exact ⟨a,b,(d.order b a).mpr ⟨P.refl ⟨_,hp⟩,fun _ e => (notMem_empty _ e).elim⟩,
    fun h => notMem_empty _ (((d.order a b).mp h).2 (mem_singleton.mpr rfl))⟩
end Inputs

end MixedBV.Ground.Relative.Native.Signed
end
