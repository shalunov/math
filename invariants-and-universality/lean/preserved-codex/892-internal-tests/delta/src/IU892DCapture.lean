import IU892DErrors

/-! Outside the internal error set the least-move branch realizes a script. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace BM
variable {w c r f g h q i j k m n x y z a b s t U W : M}

theorem Board.ag (B : Board U s w) (hi : i ∈ₘ w) (hf : MapTo f w w) (hg : MapTo g w w)
    (agree : AgreeBefore f g i) {v : M} (hr : AnchorBelow U f i v) : AnchorBelow U g i v := by
  obtain ⟨a,ha,hv⟩ := hr
  exact ⟨a,B.stable i f g a hi hf hg agree ha,hv⟩

theorem Board.realize (Z : ZF M) (hw : Omega w) (B : Board U s w) {v : M}
    (hsv : Sub s v) (avoid : ∀ h i, Stem h i w → ¬ MissedReply U h v w) :
    ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → AnchorBelow U f i v := by
  obtain ⟨R,hR⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w R
  obtain ⟨q,_,hq⟩ := Z.relation hp (fun e =>
    Routed (e (par U)) (e sndV) (e fstV) (e (par v))) (by apply D.Routed)
  change ∀ i f, Get q i f ↔ i ∈ₘ w ∧ f ∈ₘ R ∧ Routed U f i v at hq
  suffices h : ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → Get q i f by
    obtain ⟨f,hf,he⟩ := h
    exact ⟨f,hf,fun i hi => ((hq i f).mp (he i hi)).2.2.1⟩
  apply branch Z hw
  · intro z hz
    obtain ⟨u,hu,huw⟩ := hw.1.1
    have e := Z.uniqEmpty hu hz
    subst u
    obtain ⟨f,hf,he⟩ := B.start z hz
    exact ⟨f,hf,(hq z f).mpr ⟨huw,(hR _).mpr hf,⟨s,he,hsv⟩,fun i hi => (hz i hi).elim⟩⟩
  · intro i j f hi hj hf hqf
    obtain ⟨_,_,hA,hprior⟩ := (hq i f).mp hqf
    obtain ⟨h,hh,hsub⟩ := restrict_script Z hf (hw.closed Z hi)
    have nex : ∃ l g b, Succ l i ∧ MapTo g w w ∧ Sub h g ∧ HasBoth U l g b ∧ Sub b v := by
      by_contra bad
      obtain ⟨a,ha,hav⟩ := hA
      exact avoid h i ⟨hi,hh⟩ ⟨i,f,a,⟨hi,hh⟩,hf,hsub,ha,hav,bad⟩
    obtain ⟨l,g,b,hl,hg,hg',hgb,hbv⟩ := nex
    have eq := succ_eq Z hl hj
    subst l
    have agree := prefix_ag hh.1 hf hg hsub hg'
    refine ⟨g,hg,(hq j g).mpr ⟨hw.1.2 _ _ hi hj,(hR _).mpr hg,⟨b,hgb,hbv⟩,?_⟩,agree⟩
    intro k hk
    rcases (hj k).mp hk with he | rfl
    · exact B.ag (hw.closed Z hi k he) hf hg (ag_le agree (hw.transitive Z hi _ he)) (hprior k he)
    · exact B.ag hi hf hg agree hA
  · intro l u hl hu e j hj k hk
    obtain ⟨_,_,ha,he⟩ := (hq l u).mp e
    have hkl : Sub k l := by
      intro t ht
      exact ((hk t).mp ht).elim (hw.transitive Z hl _ hj t) (fun e => e.symm ▸ hj)
    have hkw := hw.1.2 _ _ (hw.closed Z hl _ hj) hk
    refine (hq k u).mpr ⟨hkw,(hR _).mpr hu,?_,fun t ht => he t (hkl _ ht)⟩
    rcases hw.trichotomy Z hkw hl with h | h | h
    · exact he k h
    · exact h.symm ▸ ha
    · exact (Z.irrefl _ (hkl _ h)).elim
  · intro i f g hi hf hg e agree
    obtain ⟨_,_,ha,hb⟩ := (hq i f).mp e
    exact (hq i g).mpr ⟨hi,(hR _).mpr hg,B.ag hi hf hg agree ha,fun k hk =>
      B.ag (hw.closed Z hi k hk) hf hg (ag_le agree (hw.transitive Z hi _ hk)) (hb k hk)⟩

theorem Board.capture (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (B : Board U s w) {H : M} (hH : Graph H w)
    (enum : ∀ h, (∃ i, Get H i h) ↔ ∃ n, n ∈ₘ w ∧ MapTo h n w) :
    ∃ e, MeagerIn e c w ∧ ∀ v, v ∈ₘ c → Sub s v → (¬ v ∈ₘ e) →
      ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → AnchorBelow U f i v := by
  obtain ⟨e,hm,he⟩ := B.errors Z hw hc hH enum
  exact ⟨e,hm,fun v hv hsv hn => B.realize Z hw hsv (fun h i hi h' => hn (he v h i hv hi h'))⟩

#check Board.capture
#print axioms Board.capture
end BM
end IU.SmallTests
