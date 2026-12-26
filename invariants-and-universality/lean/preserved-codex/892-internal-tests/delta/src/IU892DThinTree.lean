import IU892DCompact
import IU892DSplitCylinders

/-! Cylinders of the Borel set passing one fixed positive rational
test form a tree. If each internal level has such a cylinder, the
binary width bound gives an internal path through all these levels. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {mu a b c w o d f i j p q : M}

def Heavy (mu a b o d f i p : M) : Prop :=
  ∃ s, MapTo s i b ∧ Sub s f ∧ Cylinder p s a ∧ PositiveAt mu p o d

theorem heavyD (mu a b o d f i p : α) :
    D fun e : α → M => Heavy (e mu) (e a) (e b) (e o) (e d) (e f) (e i) (e p) := by
  unfold Heavy
  apply D.ex; apply D.conj; apply D.MapTo; apply D.conj; apply D.sub
  apply D.conj; apply D.Cylinder; apply D.PositiveAt

theorem Heavy.borel (Z : ZF M) (hb : Binary b) (ha : BorelSet a c w)
    (hi : i ∈ₘ w) (h : Heavy mu a b o d f i p) : BorelSet p c w := by
  obtain ⟨s,hs,_,hp,_⟩ := h
  exact hp.borel Z ha ⟨b,i,hb,hi,hs⟩

theorem Heavy.decrease (Z : ZF M) (hf : MapTo f w w) (hij : Sub i j)
    (h : Heavy mu a b o d f i p) (k : Heavy mu a b o d f j q) : Sub q p := by
  obtain ⟨s,hs,hsf,hp,_⟩ := h
  obtain ⟨t,ht,htf,hq,_⟩ := k
  have hst := prefixes_sub Z hs.1 ht.1 hf.1.2.2 hsf htf hij
  intro x hx
  obtain ⟨hxa,htx⟩ := (hq x).mp hx
  exact (hp x).mpr ⟨hxa,BM.sub_trans hst htx⟩

theorem heavy_path (Z : ZF M) (hw : Omega w) (hb : Binary b)
    (hm : Probability mu c w) (ha : BorelSet a c w)
    (levels : ∀ i, i ∈ₘ w → ∃ s p, MapTo s i b ∧ Cylinder p s a ∧ PositiveAt mu p o d) :
    ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → ∃ p, Heavy mu a b o d f i p := by
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨u,hu⟩ := Z.product w r
  obtain ⟨q,_,hq⟩ := Z.relation hu (fun e => ∃ p,
    Heavy (e (par mu)) (e (par a)) (e (par b)) (e (par o)) (e (par d)) (e sndV) (e fstV) p)
    (by apply D.ex; apply heavyD)
  change ∀ i f, Get q i f ↔ i ∈ₘ w ∧ f ∈ₘ r ∧ ∃ p, Heavy mu a b o d f i p at hq
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  have hbw : b ∈ₘ w := by
    obtain ⟨z',l,hz',hl,hb'⟩ := id hb
    have e := Z.uniqEmpty hz' hz
    subst z'
    exact hw.1.2 l b (hw.1.2 z l hzw hl) hb'
  suffices h : ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → Get q i f by
    obtain ⟨f,hf,h⟩ := h
    exact ⟨f,hf,fun i hi => ((hq i f).mp (h i hi)).2.2⟩
  apply Koenig.branch Z hw
  · intro i hi
    obtain ⟨s,p,hs,hp,hpos⟩ := levels i hi
    have hs' : MapTo s i w := ⟨hs.1,fun _ _ e => hb.subOmega Z hw _ (hs.range e)⟩
    obtain ⟨f,hf,hsf⟩ := BM.pad Z hs' (hw.closed Z hi) hzw
    exact ⟨f,hf,(hq i f).mpr ⟨hi,(hr f).mpr hf,p,s,hs,hsf,hp,hpos⟩⟩
  · intro j f hj _ h i hij
    obtain ⟨_,hfr,p,s,hs,hsf,hp,hpos⟩ := (hq j f).mp h
    have hi := hw.closed Z hj i hij
    obtain ⟨t,ht,hts⟩ := BM.restrict_script Z hs (hw.transitive Z hj i hij)
    obtain ⟨v,hv⟩ := Z.cylinder a t
    have hpv : Sub p v := by
      intro x hx
      obtain ⟨hxa,hsx⟩ := (hp x).mp hx
      exact (hv x).mpr ⟨hxa,BM.sub_trans hts hsx⟩
    exact (hq i f).mpr ⟨hi,hfr,v,t,ht,BM.sub_trans hts hsf,hv,
      hm.mono Z hw (hp.borel Z ha ⟨b,j,hb,hj,hs⟩) (hv.borel Z ha ⟨b,i,hb,hi,ht⟩) hpv hpos⟩
  · intro i f g hi _ hg h hfg
    obtain ⟨_,_,p,s,hs,hsf,hp,hpos⟩ := (hq i f).mp h
    exact (hq i g).mpr ⟨hi,(hr g).mpr hg,p,s,hs,
      BM.sub_of_ag Z hs.1 hg (hw.closed Z hi) hsf hfg,hp,hpos⟩
  · intro i _
    refine ⟨b,hbw,fun j _ hij f t hf h ht => ?_⟩
    obtain ⟨_,_,_,s,hs,hsf,_⟩ := (hq j f).mp h
    obtain ⟨v,hv⟩ := hs.total hij
    have eq := hf.single (BM.sub_read hsf hv) ht
    exact eq ▸ hs.range hv

#check heavy_path
#print axioms heavyD
#print axioms Heavy.borel
#print axioms Heavy.decrease
#print axioms heavy_path
end IU.SmallTests.DMeasure
