import IU892DStrips
import IU892DContinuity

/-! Retain one strict rational cut in all finite approximations
by internal recursion. The branch belongs to the model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


theorem strip_sequence (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hG : Graph G w) (hop : ∀ i b, Get G i b → OpenIn b c w)
    (ha : MeetIn a c G w) (hpos : PositiveAt mu a o d) :
    ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → ∃ v, Strip v a G f c i ∧ PositiveAt mu v o d := by
  have ha' := meet_borel Z hG (fun _ _ h => open_borel Z hw hc (hop _ _ h)) ha
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w r
  obtain ⟨q,_,he⟩ := Z.relation hp (fun e => ∃ v, Strip v (e (par a)) (e (par G))
      (e sndV) (e (par c)) (e fstV) ∧ PositiveAt (e (par mu)) v (e (par o)) (e (par d)))
    (by apply D.ex; apply D.conj; apply stripD; apply D.PositiveAt)
  change ∀ i f, Get q i f ↔ i ∈ₘ w ∧ f ∈ₘ r ∧ ∃ v, Strip v a G f c i ∧ PositiveAt mu v o d at he
  suffices h : ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → Get q i f by
    obtain ⟨f,hf,h⟩ := h
    exact ⟨f,hf,fun i hi => ((he i f).mp (h i hi)).2.2⟩
  apply BM.branch Z hw
  · intro z hz
    obtain ⟨t,ht,htw⟩ := hw.1.1
    have eq := Z.uniqEmpty ht hz
    subst t
    obtain ⟨f,⟨hf,_⟩,_⟩ := Z.constScript htw
    exact ⟨f,hf,(he z f).mpr ⟨htw,(hr f).mpr hf,a,fun x => ⟨fun hx =>
      ⟨hx,fun j _ _ _ hj => (hz j hj).elim⟩,And.left⟩,hpos⟩⟩
  · intro i j f hi hj hf hq
    obtain ⟨v,hv,hpos'⟩ := ((he i f).mp hq).2.2
    obtain ⟨b,hb⟩ := hG.2.1 i hi
    have hvb : Sub v b := fun x hx => ((ha x).mp (hv.sub _ hx)).2 i b hi hb
    obtain ⟨n,u,t,hn,hu,ht,hpt⟩ := retain_inside_open Z hw hc hm
      (hv.borel Z hw hc hG hf hi ha') (hop _ _ hb) hvb hpos'
    obtain ⟨g,hg,hfg,hgn⟩ := BM.change_move Z hf hi hn
    obtain ⟨s,hs⟩ := strip_exists Z a G g c j
    have hs' := (hv.agree hf hg hfg).next Z hG hg hs hj hb hgn hu
    have eq : t = s := Z.ext fun x => (ht x).trans (hs' x).symm
    exact ⟨g,hg,(he j g).mpr ⟨hw.1.2 i j hi hj,(hr _).mpr hg,s,hs,eq ▸ hpt⟩,hfg⟩
  · intro i f hi hf hq j hj k hk
    obtain ⟨v,hv,hpos'⟩ := ((he i f).mp hq).2.2
    obtain ⟨t,ht⟩ := strip_exists Z a G f c k
    have hki : Sub k i := fun x hx =>
      ((hk x).mp hx).elim (hw.transitive Z hi j hj x) (fun e => e.symm ▸ hj)
    have hkw := hw.1.2 j k (hw.closed Z hi j hj) hk
    exact (he k f).mpr ⟨hkw,(hr _).mpr hf,t,ht,
      hm.mono Z hw (hv.borel Z hw hc hG hf hi ha') (ht.borel Z hw hc hG hf hkw ha')
        (ht.antitone hv hki) hpos'⟩
  · intro i f g hi hf hg hq hfg
    obtain ⟨v,hv,hpos'⟩ := ((he i f).mp hq).2.2
    exact (he i g).mpr ⟨hi,(hr _).mpr hg,v,hv.agree hf hg hfg,hpos'⟩

#check strip_sequence
#print axioms strip_sequence
end DMeasure
end IU.SmallTests
