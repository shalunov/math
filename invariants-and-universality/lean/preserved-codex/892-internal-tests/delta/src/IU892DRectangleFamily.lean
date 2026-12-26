import IU892DRectangleSigma
import IU892DPairFinal

/-! Enumerate the bins at one internal level and form the corresponding
sequence of labeled rectangles. Repeated occurrences give the same
rectangle because the labeling is a single internal function. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c a b T H k n F R p q t h : M}

theorem enumerate_bins (Z : ZF M) (hw : Omega w) (hb : Binary b) (hk : k ∈ₘ w)
    (hT : PowerOf T k b) : ∃ R, MapTo R w T ∧ ∀ t, t ∈ₘ T → ∃ i, Get R i t := by
  obtain ⟨W,_,_,hW,hWr,_⟩ := Pairing.enumerations Z hw
  obtain ⟨z,o,hz,_,ho⟩ := id hb
  obtain ⟨u,hru,_⟩ := BM.pad Z (hz.map b) (j := k)
    (fun i hi => (hz i hi).elim) ((ho o).mpr (.inr rfl))
  have hut := (hT u).mpr hru
  obtain ⟨R,hR,he⟩ := Z.makeMap w T (fun e => ∃ t, Get (e (par W)) (e fstV) t ∧
    ((t ∈ₘ e (par T) ∧ e sndV = t) ∨ (¬ t ∈ₘ e (par T) ∧ e sndV = e (par u))))
    (by
      apply D.ex; apply D.conj; apply D.Get; apply D.disj
      apply D.conj; apply D.atom; apply D.eq
      apply D.conj; apply D.neg; apply D.atom; apply D.eq)
    (by
      intro i hi
      obtain ⟨s,hs⟩ := hW.2.1 i hi
      change ∃! t, t ∈ₘ T ∧ ∃ y, Get W i y ∧
        ((y ∈ₘ T ∧ t = y) ∨ (¬ y ∈ₘ T ∧ t = u))
      by_cases h : s ∈ₘ T
      · refine ⟨s,⟨h,s,hs,.inl ⟨h,rfl⟩⟩,?_⟩
        rintro t ⟨_,y,hy,e⟩
        have eq := hW.2.2 _ _ _ hy hs
        subst y
        exact (e.resolve_right (fun g => g.1 h)).2
      · refine ⟨u,⟨hut,s,hs,.inr ⟨h,rfl⟩⟩,?_⟩
        rintro t ⟨_,y,hy,e⟩
        have eq := hW.2.2 _ _ _ hy hs
        subst y
        exact (e.resolve_left (fun g => h g.1)).2)
  change ∀ i s, Get R i s → ∃ t, Get W i t ∧ ((t ∈ₘ T ∧ s = t) ∨ (¬ t ∈ₘ T ∧ s = u)) at he
  refine ⟨R,hR,fun t ht => ?_⟩
  obtain ⟨i,hi⟩ := (hWr t).mpr ⟨b,k,hb,hk,(hT t).mp ht⟩
  obtain ⟨s,hs⟩ := hR.total (hW.domain hi)
  obtain ⟨t',ht',e⟩ := he i s hs
  have eq := hW.2.2 _ _ _ ht' hi
  subst t'
  exact ⟨i,(e.resolve_right (fun g => g.1 ht)).2 ▸ hs⟩

def Tile (p F t c a : M) : Prop :=
  ∃ s A B, Get F t s ∧ Cylinder A t c ∧ Cylinder B s a ∧ ProductOf p A B

theorem tileD (p F t c a : α) :
    D fun e : α → M => Tile (e p) (e F) (e t) (e c) (e a) := by
  unfold Tile
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.Get
  apply D.conj; apply D.Cylinder; apply D.conj; apply D.Cylinder; apply D.ProductOf

theorem tile_unique (Z : ZF M) (hF : MapTo F T H)
    (hp : Tile p F t c a) (hq : Tile q F t c a) : p = q := by
  obtain ⟨s,A,B,hs,hA,hB,hp⟩ := hp
  obtain ⟨s',A',B',hs',hA',hB',hq⟩ := hq
  have eq := hF.single hs' hs
  subst s'
  have eA : A' = A := Z.ext fun x => (hA' x).trans (hA x).symm
  have eB : B' = B := Z.ext fun x => (hB' x).trans (hB x).symm
  subst A' B'
  exact Z.ext fun x => (hp x).trans (hq x).symm

theorem tile_sub (hh : ProductOf h c c) (ha : Sub a c) (hp : Tile p F t c a) : Sub p h := by
  obtain ⟨_,A,B,_,hA,hB,he⟩ := hp
  intro u hu
  obtain ⟨x,y,hx,hy,eq⟩ := (he u).mp hu
  exact hh.get ((hA x).mp hx).1 (ha y ((hB y).mp hy).1) eq

theorem tile_sequence (Z : ZF M) (hh : ProductOf h c c) (ha : Sub a c)
    (hR : MapTo R w T) (hF : MapTo F T H) :
    ∃ g, Graph g w ∧ ∀ i p, Get g i p → ∃ t, Get R i t ∧ Tile p F t c a := by
  obtain ⟨u,hu⟩ := Z.power h
  obtain ⟨g,hg,he⟩ := Z.makeMap w u (fun e =>
    ∃ t, Get (e (par R)) (e fstV) t ∧ Tile (e sndV) (e (par F)) t (e (par c)) (e (par a)))
    (by apply D.ex; apply D.conj; apply D.Get; apply tileD) (by
      intro i hi
      obtain ⟨t,ht⟩ := hR.total hi
      obtain ⟨s,hs⟩ := hF.total (hR.range ht)
      obtain ⟨A,hA⟩ := Z.cylinder c t
      obtain ⟨B,hB⟩ := Z.cylinder a s
      obtain ⟨p,hp⟩ := Z.product A B
      have h : Tile p F t c a := ⟨s,A,B,hs,hA,hB,hp⟩
      refine ⟨p,⟨(hu p).mpr (tile_sub hh ha h),t,ht,h⟩,?_⟩
      rintro q ⟨_,t',ht',h'⟩
      have eq : t' = t := hR.single ht' ht
      subst t'
      exact tile_unique Z hF h' h)
  exact ⟨g,hg.1,he⟩

#check tile_sequence
#print axioms enumerate_bins
#print axioms tileD
#print axioms tile_unique
#print axioms tile_sub
#print axioms tile_sequence
end IU.SmallTests.DMeasure
