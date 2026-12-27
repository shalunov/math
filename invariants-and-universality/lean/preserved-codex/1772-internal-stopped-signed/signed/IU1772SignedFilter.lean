import IU1772SignedProjection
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

/-! Projection of a supplied successor filter and explicit signed marks. -/
variable {P : InternalForcing M}
namespace Inputs
variable (d : Inputs P n t j U F H)
include d

def prefixFilter (G : Set d.next.Conditions) : Set P.Conditions :=
  {p | ∃ f, ∃ r ∈ G, r.val = pair p.val f}

theorem generic {G : Set d.next.Conditions} (hG : Generic d.next G) :
    Generic P (d.prefixFilter G) := by
  have mem (r : d.next.Conditions) {x y : ZFSet.{u}} (e : r.val = pair x y) :
      pair x y ∈ d.next.carrier := e ▸ r.property
  constructor
  · obtain ⟨p,hp⟩ := hG.nonempty
    obtain ⟨a,ha,f,_,e,_⟩ := mem_pairSep.mp p.property
    exact ⟨⟨_,ha⟩,_,p,hp,e⟩
  · rintro a b ⟨f,r,hr,er⟩ ⟨g,s,hs,es⟩
    obtain ⟨v,hv,vr,vs⟩ := hG.directed hr hs
    obtain ⟨c,hc,l,_,ev,_⟩ := mem_pairSep.mp v.property
    unfold InternalForcing.le at vr vs
    rw [ev,er] at vr
    rw [ev,es] at vs
    exact ⟨⟨_,hc⟩,⟨_,v,hv,ev⟩,((d.order (mem v ev) (mem r er)).mp vr).1,
      ((d.order (mem v ev) (mem s es)).mp vs).1⟩
  · rintro a b ⟨f,r,hr,er⟩ le
    -- A weaker prefix may not retain the marks. Drop them all.
    obtain ⟨_,hs,_⟩ := d.carrier.mp (mem r er)
    have m := empty_mem d.space d.index
    have h := small_sub d.space d.small (short_iff.mp hs).2.2 m
      (fun _ k => (notMem_empty _ k).elim)
    have x : pair b.val ∅ ∈ d.next.carrier :=
      d.carrier.mpr ⟨b.property,short_iff.mpr ⟨fun _ k => (notMem_empty _ k).elim,m,h⟩,
        fun _ _ k => (notMem_empty _ k).elim⟩
    refine ⟨∅,⟨_,x⟩,hG.upward hr ?_,rfl⟩
    unfold InternalForcing.le
    rw [er]
    exact (d.order (mem r er) x).mpr ⟨le,fun _ k => (notMem_empty _ k).elim⟩
  · intro D hd _ dense
    have W := d.space
    have v := two hd d.index
    obtain ⟨Y,hy,k⟩ := select W d.next.carrier_mem v
      (splitTest W input (fun _ x _ => x ∈ D) (Test.mem Slot.new.up (parameter v 0).up.up))
    have l : Y ⊆ d.next.carrier := fun _ e => ((k _).mp e).1
    have u (r : d.next.Conditions) : ∃ s, d.next.le s r ∧ s.val ∈ Y := by
      obtain ⟨p,hp,f,hf,e,_⟩ := mem_pairSep.mp r.property
      obtain ⟨b,le,z⟩ := dense ⟨_,hp⟩
      obtain ⟨a,h⟩ := d.lift_prefix (mem r e) b.property le
      refine ⟨⟨_,a⟩,?_,(k _).mpr ⟨a,split_iff.mpr
        ⟨W.down P.carrier_mem b.property,(short_iff.mp hf).2.1,z⟩⟩⟩
      unfold InternalForcing.le
      rw [e]
      exact h
    obtain ⟨r,hr,y⟩ := hG.meets hy l u
    obtain ⟨a,_,f,_,e,z⟩ := ((k _).mp y).2
    exact ⟨⟨a,(d.carrier.mp (mem r e)).1⟩,⟨_,r,hr,e⟩,z⟩

theorem singleton_iff (hp : p ∈ P.carrier) (ha : a ∈ letters t)
    (hD : D ∈ M) (ho : OrdinalSet D) (dn : D ∈ n) (hi : i ∈ D) :
    pair p {pair j a} ∈ d.next.carrier ↔
      One M P.carrier P.orderCode U t p a ∧ Two M P.carrier P.orderCode F H t p a a := by
  have W := d.space
  have m := W.pairing d.index (W.down (letters_mem W d.vertices) ha)
  have small : SmallIn M n {pair j a} := by
    refine ⟨D,dn,ho,_,singleton_mem W (W.pairing m (W.down hD hi)),⟨?_,?_⟩,?_⟩
    · intro z e
      rw [mem_singleton.mp e]
      exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,hi⟩
    · intro z e
      rw [mem_singleton.mp e]
      exact ⟨i,mem_singleton.mpr rfl,fun _ l => (pair_inj.mp (mem_singleton.mp l)).2⟩
    · exact fun _ _ _ k l => (pair_inj.mp ((mem_singleton.mp k).trans (mem_singleton.mp l).symm)).1
  have s : ({pair j a} : ZFSet.{u}) ∈ support M n t j :=
    short_iff.mpr ⟨single_sub (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,ha⟩),singleton_mem W m,small⟩
  rw [d.carrier,and_iff_right hp,and_iff_right s]
  constructor
  · intro k
    have l := k a ha (mem_singleton.mpr rfl)
    exact ⟨l.1,l.2 _ ha (mem_singleton.mpr rfl)⟩
  · intro k b _ hb
    rw [(pair_inj.mp (mem_singleton.mp hb)).2]
    refine ⟨k.1,?_⟩
    intro c _ hc
    rw [(pair_inj.mp (mem_singleton.mp hc)).2]
    exact k.2

theorem image_generic (hD : D ∈ M) (ho : OrdinalSet D) (dn : D ∈ n) (hi : i ∈ D)
    (hx : x ∈ t) (hz : z ∈ t)
    {A R Z : Code P} (u : ReadsTable P U A) (r : ReadsTable P F R) (k : ReadsTable P H Z)
    {G : Set P.Conditions} (hG : Generic P G) :
    (∃ p ∈ G, pair p.val {pair j (image x z)} ∈ d.next.carrier) ↔
      (x ∈ z ∧ pair x z ∈ A.get G) ∧ (pair x x ∈ R.get G ↔ pair z z ∈ Z.get G) := by
  have l := image_read d.space d.vertices hx hz hG d.window u
  have m := pair_read d.space d.vertices hx hx hz hz hG d.guest d.host r k
  have a := shapes.mpr (.inl ⟨x,hx,z,hz,rfl⟩)
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨o,t⟩ := (d.singleton_iff p.property a hD ho dn hi).mp h
    exact ⟨l.mp ⟨p,hp,o⟩,(m.mp ⟨p,hp,t⟩).2⟩
  · rintro ⟨h,e⟩
    obtain ⟨p,hp,o⟩ := l.mpr h
    obtain ⟨q,hq,t⟩ := m.mpr ⟨by simp,e⟩
    obtain ⟨v,hv,vp,vq⟩ := hG.directed hp hq
    exact ⟨_,hv,(d.singleton_iff v.property a hD ho dn hi).mpr ⟨one_mono vp o,two_mono vq t⟩⟩
end Inputs

end MixedBV.Ground.Relative.Native.Signed
end
