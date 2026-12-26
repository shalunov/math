import IU892DKoenig
import IU892DMeasureOpen
import IU892DErrors

/-! Internal compactness in the form used by the measure game.
If no uniform cylinder depth worked, a branch would share every prefix
both with the closed set and with the complement of the open set. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.DMeasure
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w b c k a f i j n u t : M}

def Split (k a c i f : M) : Prop :=
  ∃ x y, x ∈ₘ k ∧ y ∈ₘ c ∧ ¬ y ∈ₘ a ∧ AgreeBefore f x i ∧ AgreeBefore f y i

theorem splitD (k a c i f : α) :
    D fun e : α → M => Split (e k) (e a) (e c) (e i) (e f) := by
  unfold Split
  apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.atom
  apply D.conj; apply D.neg; apply D.atom; apply D.conj; apply D.AgreeBefore; apply D.AgreeBefore

theorem split_digit (hc : PowerOf c w b) (hi : i ∈ₘ w)
    (hij : i ∈ₘ j) (h : Split k a c j f) (ht : Get f i t) : t ∈ₘ b := by
  obtain ⟨_,y,_,hy,_,_,hfy⟩ := h
  have g := (hc y).mp hy
  obtain ⟨v,hv⟩ := g.total hi
  have e := hfy i hij t v ht hv
  exact e.symm ▸ g.range hv

theorem split_path (Z : ZF M) (hw : Omega w) (hb : Binary b) (hc : PowerOf c w b)
    (levels : ∀ i, i ∈ₘ w → ∃ f, MapTo f w w ∧ Split k a c i f) :
    ∃ f, f ∈ₘ c ∧ ∀ i, i ∈ₘ w → Split k a c i f := by
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w r
  obtain ⟨q,_,hq⟩ := Z.relation hp
    (fun e => Split (e (par k)) (e (par a)) (e (par c)) (e fstV) (e sndV)) (by apply splitD)
  change ∀ i f, Get q i f ↔ i ∈ₘ w ∧ f ∈ₘ r ∧ Split k a c i f at hq
  have hbw : b ∈ₘ w := by
    obtain ⟨z,o,hz,ho,hb'⟩ := hb
    obtain ⟨y,hy,hyw⟩ := hw.1.1
    have e := Z.uniqEmpty hy hz
    subst y
    exact hw.1.2 o b (hw.1.2 z o hyw ho) hb'
  suffices h : ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → Get q i f by
    obtain ⟨f,hf,h⟩ := h
    have split (i : M) (hi : i ∈ₘ w) : Split k a c i f := ((hq i f).mp (h i hi)).2.2
    refine ⟨f,(hc f).mpr ⟨hf.1,?_⟩,split⟩
    intro i t ht
    have hi := hf.1.domain ht
    obtain ⟨j,hj⟩ := Z.succ i
    have hjw := hw.1.2 i j hi hj
    exact split_digit hc hi (BM.succ_hit hj) (split j hjw) ht
  apply Koenig.branch Z hw
  · intro i hi
    obtain ⟨f,hf,h⟩ := levels i hi
    exact ⟨f,hf,(hq i f).mpr ⟨hi,(hr f).mpr hf,h⟩⟩
  · intro j f hj _ h i hij
    obtain ⟨_,hfr,x,y,hx,hy,hya,hfx,hfy⟩ := (hq j f).mp h
    have he := hw.transitive Z hj i hij
    exact (hq i f).mpr ⟨hw.closed Z hj i hij,hfr,x,y,hx,hy,hya,
      BM.ag_le hfx he,BM.ag_le hfy he⟩
  · intro i f g hi hf hg h hfg
    obtain ⟨_,_,x,y,hx,hy,hya,hfx,hfy⟩ := (hq i f).mp h
    exact (hq i g).mpr ⟨hi,(hr _).mpr hg,x,y,hx,hy,hya,
      BM.ag_trans Z hw hf hi (BM.ag_symm hfg) hfx,BM.ag_trans Z hw hf hi (BM.ag_symm hfg) hfy⟩
  · intro i hi
    exact ⟨b,hbw,fun j _ hij f _ _ h ht => split_digit hc hi hij ((hq j f).mp h).2.2 ht⟩

theorem closed_subset_core (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hk : Closed k c w) (ha : OpenIn a c w) (hka : Sub k a) :
    ∃ n u, n ∈ₘ w ∧ Core u a c n ∧ Sub k u := by
  obtain ⟨b,hb,hc⟩ := hc
  have script (x : M) (hx : x ∈ₘ c) : MapTo x w w := by
    have h := (hc x).mp hx
    exact ⟨h.1,fun _ _ e => hb.subOmega Z hw _ (h.range e)⟩
  by_contra miss
  have levels (i : M) (hi : i ∈ₘ w) : ∃ f, MapTo f w w ∧ Split k a c i f := by
    obtain ⟨u,hu⟩ := core_exists Z a c i
    by_contra bad
    apply miss
    refine ⟨i,u,hi,hu,fun x hx => ?_⟩
    have hxc := hk.1 x hx
    have hxf := script x hxc
    obtain ⟨s,hs,hsx⟩ := BM.restrict_script Z hxf (hw.closed Z hi)
    refine (hu x).mpr ⟨hxc,s,hs.1,hsx,fun y hy hsy => ?_⟩
    by_contra hya
    exact bad ⟨x,hxf,x,y,hx,hy,hya,BM.ag_self hxf i,
      BM.prefix_ag hs.1 hxf (script y hy) hsx hsy⟩
  obtain ⟨f,hf,h⟩ := split_path Z hw hb hc levels
  have hfk : f ∈ₘ k := by
    by_contra hfk
    obtain ⟨hkc,d,hd,hop⟩ := hk
    obtain ⟨s,⟨_,i,_,hi,hs⟩,hsf,he⟩ := hop.2 f ((hd f).mpr ⟨hf,hfk⟩)
    obtain ⟨x,_,hx,_,_,hfx,_⟩ := h i hi
    have hxc := hkc x hx
    have hsx := BM.sub_of_ag Z hs.1 (script x hxc) (hw.closed Z hi) hsf hfx
    exact ((hd x).mp (he x hxc hsx)).2 hx
  obtain ⟨s,⟨_,i,_,hi,hs⟩,hsf,he⟩ := ha.2 f (hka f hfk)
  obtain ⟨_,y,_,hy,hya,_,hfy⟩ := h i hi
  exact hya (he y hy (BM.sub_of_ag Z hs.1 (script y hy) (hw.closed Z hi) hsf hfy))

#check closed_subset_core
#print axioms splitD
#print axioms split_digit
#print axioms split_path
#print axioms closed_subset_core
end IU.SmallTests.DMeasure
