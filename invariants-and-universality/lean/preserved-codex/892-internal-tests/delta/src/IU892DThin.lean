import IU892DThinTree
import IU892DContinuity

/-! Uniform smallness of the level cylinders of a Borel set with null
singletons. The fixed positive cut would survive along a heavy path,
where the intersection can contain only the path itself. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
universe u
variable {M : Type u} [L.Structure M]
variable {mu a b c w o d f : M}

theorem heavy_atom (Z : ZF M) (hw : Omega w) (hb : Binary b) (hc : PowerOf c w b)
    (hm : Probability mu c w) (ha : BorelSet a c w) (ho : One o) (hd : d ∈ₘ w)
    (hf : MapTo f w w) (h : ∀ i, i ∈ₘ w → ∃ p, Heavy mu a b o d f i p) :
    ∃ s, f ∈ₘ a ∧ Singleton s f ∧ ¬ NullBorel mu s c w := by
  obtain ⟨u,hu⟩ := Z.borels c w
  obtain ⟨g,hg,he⟩ := Z.makeMap w u (fun e =>
      Heavy (e (par mu)) (e (par a)) (e (par b)) (e (par o)) (e (par d))
        (e (par f)) (e fstV) (e sndV)) (by apply heavyD) (by
      intro i hi
      obtain ⟨p,hp⟩ := h i hi
      refine ⟨p,⟨(hu p).mpr (hp.borel Z hb ha hi),hp⟩,?_⟩
      rintro q ⟨_,hq⟩
      change Heavy mu a b o d f i q at hq
      exact Z.ext fun x =>
        ⟨hp.decrease Z hf (BM.sub_refl i) hq x,hq.decrease Z hf (BM.sub_refl i) hp x⟩)
  change ∀ i p, Get g i p → Heavy mu a b o d f i p at he
  have bor : ∀ i p, Get g i p → BorelSet p c w := fun _ _ e => (hu _).mp (hg.range e)
  obtain ⟨s,hs⟩ := Z.meet c g w
  have nn : ¬ NullBorel mu s c w := by
    refine inter_nonnull Z hw hm hg.1 bor ?_ hs ho hd ?_
    · intro i j p q hij hp hq
      exact (he i p hp).decrease Z hf (hw.transitive Z (hg.1.domain hq) i hij) (he j q hq)
    · intro i p hp
      obtain ⟨_,_,_,_,hpos⟩ := he i p hp
      exact hpos
  have point : ∃ x, x ∈ₘ s := by
    by_contra empty
    have hz : EmptySet s := fun x hx => empty ⟨x,hx⟩
    have hbs := meet_borel Z hg.1 bor hs
    obtain ⟨v,hv,hmap,_,hzero,_⟩ := hm
    obtain ⟨r,hr⟩ := hmap.2.1 s ((hv s).mpr hbs)
    exact nn ⟨hbs,r,hr,hzero s r hz hr⟩
  have eq (x : M) (hx : x ∈ₘ s) : x = f := by
    obtain ⟨hxc,hx'⟩ := (hs x).mp hx
    have hxm := (hc x).mp hxc
    apply Z.mapExt hxm.1 hf.1
    intro i hi t v ht hv
    obtain ⟨j,hj⟩ := Z.succ i
    have hjw := hw.1.2 i j hi hj
    obtain ⟨p,hp⟩ := hg.total hjw
    obtain ⟨l,hl,hlf,hpl,_⟩ := he j p hp
    have hlx := ((hpl x).mp (hx' j p hjw hp)).2
    obtain ⟨r,hr⟩ := hl.total (BM.succ_hit hj)
    exact (hxm.single ht (BM.sub_read hlx hr)).trans (hf.single (BM.sub_read hlf hr) hv)
  obtain ⟨x,hx⟩ := point
  have hfs : f ∈ₘ s := eq x hx ▸ hx
  refine ⟨s,?_,fun y => ⟨eq y,fun e => e.symm ▸ hfs⟩,nn⟩
  obtain ⟨i,_,hi⟩ := hw.1.1
  obtain ⟨p,hp⟩ := hg.total hi
  obtain ⟨_,_,_,hpl,_⟩ := he i p hp
  exact ((hpl f).mp (((hs f).mp hfs).2 i p hi hp)).1

theorem thin_bins (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : BorelSet a c w)
    (ht : ∀ x s, x ∈ₘ a → Singleton s x → NullBorel mu s c w) (hd : d ∈ₘ w) :
    ∃ n, n ∈ₘ w ∧ ∀ s v, Word s w → Graph s n → Cylinder v s a → Budget mu v d := by
  obtain ⟨b,hb,hc⟩ := hc
  obtain ⟨o,ho,_⟩ := Z.one hw
  by_contra miss
  have levels (i : M) (hi : i ∈ₘ w) :
      ∃ s p, MapTo s i b ∧ Cylinder p s a ∧ PositiveAt mu p o d := by
    by_contra nh
    refine miss ⟨i,hi,?_⟩
    rintro s p ⟨b',j,hb',_,hs⟩ hsi hp o' ho' hpos
    have eb := BaireCat.same_binary Z hb' hb
    subst b'
    have ej := hs.1.dom_eq Z hsi
    subst j
    obtain ⟨z,hz,_⟩ := hw.1.1
    have eo : o' = o := Z.ext fun x => (ho'.single hz Z x).trans (ho.single hz Z x).symm
    subst o'
    exact nh ⟨s,p,hs,hp,hpos⟩
  obtain ⟨f,hf,hpath⟩ := heavy_path Z hw hb hm ha levels
  obtain ⟨s,hfa,hs,hn⟩ := heavy_atom Z hw hb hc hm ha ho hd hf hpath
  exact hn (ht f s hfa hs)

#check thin_bins
#print axioms heavy_atom
#print axioms thin_bins
end IU.SmallTests.DMeasure
