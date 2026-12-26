import IU892DRectangleFamily

/-! The labeled-bin test is the internal Borel union of the
corresponding rectangles. Each vertical section is exactly the
cylinder of its chosen color inside the prescribed Borel set. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
universe u
variable {M : Type u} [L.Structure M]
variable {w c a b T H k n F R g N mu d : M}

theorem tile_union_borel (Z : ZF M) (hw : Omega w) (hb : Binary b)
    (hk : k ∈ₘ w) (hn : n ∈ₘ w) (hT : PowerOf T k b) (hH : PowerOf H n b)
    (ha : BorelSet a c w) (hF : MapTo F T H)
    (hg : Graph g w) (he : ∀ i p, Get g i p → ∃ t, Get R i t ∧ Tile p F t c a)
    (hN : SeqUnion N g w) : BorelRelation N c w := by
  obtain ⟨h,hh⟩ := Z.product c c
  refine ⟨h,hh,?_,?_⟩
  · intro u hu
    obtain ⟨i,p,_,hp,hup⟩ := (hN u).mp hu
    obtain ⟨_,_,ht⟩ := he i p hp
    exact tile_sub hh ha.1 ht u hup
  · intro S hS
    refine hS.1.2.2.2.2 g N ⟨hg,?_⟩ hN
    intro i p hp
    obtain ⟨t,_,s,A,B,hs,hA,hB,he'⟩ := he i p hp
    have ht : Word t w := ⟨b,k,hb,hk,(hT t).mp (hF.1.domain hs)⟩
    have hs' : Word s w := ⟨b,n,hb,hn,(hH s).mp (hF.range hs)⟩
    exact cylinder_times_borel Z hw hS ht hA (hB.borel Z ha hs') he'

theorem tile_union_read (Z : ZF M) (hF : MapTo F T H) (hR : MapTo R w T)
    (onto : ∀ t, t ∈ₘ T → ∃ i, Get R i t)
    (hg : Graph g w) (he : ∀ i p, Get g i p → ∃ t, Get R i t ∧ Tile p F t c a)
    (hN : SeqUnion N g w) (x y : M) :
    Get N x y ↔ x ∈ₘ c ∧ y ∈ₘ a ∧ ∃ t s, Get F t s ∧ Sub t x ∧ Sub s y := by
  obtain ⟨u,hu⟩ := Z.op x y
  rw [hu.read Z N,hN u]
  constructor
  · rintro ⟨i,p,_,hp,hup⟩
    obtain ⟨t,_,s,A,B,hs,hA,hB,he'⟩ := he i p hp
    obtain ⟨hx,hy⟩ := (he'.read Z).mp ((hu.read Z p).mpr hup)
    obtain ⟨hxc,htx⟩ := (hA x).mp hx
    obtain ⟨hya,hsy⟩ := (hB y).mp hy
    exact ⟨hxc,hya,t,s,hs,htx,hsy⟩
  · rintro ⟨hxc,hya,t,s,hs,htx,hsy⟩
    obtain ⟨i,hi⟩ := onto t (hF.1.domain hs)
    have hiw := hR.1.domain hi
    obtain ⟨p,hp⟩ := hg.2.1 i hiw
    obtain ⟨t',hi',s',A,B,hs',hA,hB,he'⟩ := he i p hp
    have et := hR.single hi' hi
    subst t'
    have es := hF.single hs' hs
    subst s'
    exact ⟨i,p,hiw,hp,he'.get ((hA x).mpr ⟨hxc,htx⟩) ((hB y).mpr ⟨hya,hsy⟩) hu⟩

theorem labeled_rectangle (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hb : Binary b) (hk : k ∈ₘ w) (hn : n ∈ₘ w) (hT : PowerOf T k b) (hH : PowerOf H n b)
    (ha : BorelSet a c w) (hF : MapTo F T H)
    (hbudget : ∀ s v, s ∈ₘ H → Cylinder v s a → Budget mu v d) :
    ∃ N, BorelRelation N c w ∧
      (∀ x y, Get N x y ↔ x ∈ₘ c ∧ y ∈ₘ a ∧ ∃ t s, Get F t s ∧ Sub t x ∧ Sub s y) ∧
      ∀ x v, x ∈ₘ c → Section v N x c → Budget mu v d := by
  obtain ⟨R,hR,onto⟩ := enumerate_bins Z hw hb hk hT
  obtain ⟨h,hh⟩ := Z.product c c
  obtain ⟨g,hg,he⟩ := tile_sequence Z hh ha.1 hR hF
  obtain ⟨N,hN⟩ := Z.collect hg
  have read := tile_union_read Z hF hR onto hg he hN
  refine ⟨N,tile_union_borel Z hw hb hk hn hT hH ha hF hg he hN,read,?_⟩
  intro x v hxc hv
  obtain ⟨b',hb',hc⟩ := hc
  have eb := BaireCat.same_binary Z hb' hb
  subst b'
  have hx := (hc x).mp hxc
  obtain ⟨t,ht,htx⟩ := BM.restrict_script Z hx (hw.closed Z hk)
  obtain ⟨s,hs⟩ := hF.total ((hT t).mpr ht)
  refine hbudget s v (hF.range hs) (fun y => ?_)
  rw [hv y,read x y]
  constructor
  · rintro ⟨_,_,hya,t',s',hs',htx',hsy'⟩
    have ht' := (hT t').mp (hF.1.domain hs')
    have et : t' = t := Z.ext fun p =>
      ⟨prefixes_sub Z ht'.1 ht.1 hx.1.2.2 htx' htx (BM.sub_refl k) p,
        prefixes_sub Z ht.1 ht'.1 hx.1.2.2 htx htx' (BM.sub_refl k) p⟩
    subst t'
    have es := hF.single hs' hs
    subst s'
    exact ⟨hya,hsy'⟩
  · rintro ⟨hya,hsy⟩
    exact ⟨ha.1 y hya,hxc,hya,t,s,hs,htx,hsy⟩

#check labeled_rectangle
#print axioms tile_union_borel
#print axioms tile_union_read
#print axioms labeled_rectangle
end IU.SmallTests.DMeasure
