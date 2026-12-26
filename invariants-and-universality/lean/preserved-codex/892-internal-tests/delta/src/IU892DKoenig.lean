import IU892DKoenigFinite

/-! Prune a tree to those internal prefixes with arbitrarily long
extensions. The finite bound on the next digit makes this pruned tree
progressive. The model's least-move construction then gives one script
simultaneously satisfying every level. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open FirstOrder Language
namespace IU.SmallTests.Koenig
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w q i j b f g : M}

def Live (q w f i : M) : Prop :=
  ∀ n, n ∈ₘ w → ∃ l u, l ∈ₘ w ∧ n ∈ₘ l ∧ MapTo u w w ∧ Get q l u ∧ AgreeBefore f u i

theorem liveD (q w f i : α) :
    D fun e : α → M => Live (e q) (e w) (e f) (e i) := by
  unfold Live
  apply D.all; apply D.imp; apply D.atom; apply D.ex; apply D.ex
  apply D.conj; apply D.atom; apply D.conj; apply D.atom; apply D.conj; apply D.MapTo
  apply D.conj; apply D.Get; apply D.AgreeBefore

theorem live_agree (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w) (hf : MapTo f w w)
    (h : Live q w f i) (hag : AgreeBefore f g i) : Live q w g i := by
  intro n hn
  obtain ⟨l,u,hl,hn',hu,hq,hfu⟩ := h n hn
  exact ⟨l,u,hl,hn',hu,hq,BM.ag_trans Z hw hf hi (BM.ag_symm hag) hfu⟩

theorem live_step (Z : ZF M) (hw : Omega w) (hi : i ∈ₘ w) (hj : Succ j i)
    (hf : MapTo f w w) (h : Live q w f i) (hb : b ∈ₘ w)
    (bound : ∀ l, l ∈ₘ w → i ∈ₘ l → ∀ u a, MapTo u w w → Get q l u → Get u i a → a ∈ₘ b) :
    ∃ g, MapTo g w w ∧ Live q w g j ∧ AgreeBefore f g i := by
  have small : LiveBelow q w f i b := by
    intro n hn
    obtain ⟨m,hm,him,hnm⟩ := above_two Z hw hi hn
    obtain ⟨l,u,hl,hml,hu,hq,hfu⟩ := h m hm
    obtain ⟨a,ha⟩ := hu.total hi
    have hsub := hw.transitive Z hl m hml
    exact ⟨a,bound l hl (hsub i him) u a hu hq ha,l,u,hl,hsub n hnm,hu,hq,hfu,ha⟩
  obtain ⟨a,_,ha⟩ := finite_move Z hw hb small
  obtain ⟨_,g,_,_,hg,_,hfg,hga⟩ := ha i hi
  refine ⟨g,hg,?_,hfg⟩
  intro n hn
  obtain ⟨l,u,hl,hnl,hu,hq,hfu,hua⟩ := ha n hn
  refine ⟨l,u,hl,hnl,hu,hq,fun k hk => ?_⟩
  rcases (hj k).mp hk with hki | e
  · exact BM.ag_trans Z hw hf hi (BM.ag_symm hfg) hfu k hki
  · subst k
    exact fun _ _ h₁ h₂ => (hg.single h₁ hga).trans (hu.single hua h₂)

theorem branch (Z : ZF M) (hw : Omega w) (q : M)
    (levels : ∀ i, i ∈ₘ w → ∃ f, MapTo f w w ∧ Get q i f)
    (down : ∀ j f, j ∈ₘ w → MapTo f w w → Get q j f → ∀ i, i ∈ₘ j → Get q i f)
    (stable : ∀ i f g, i ∈ₘ w → MapTo f w w → MapTo g w w →
      Get q i f → AgreeBefore f g i → Get q i g)
    (width : ∀ i, i ∈ₘ w → ∃ b, b ∈ₘ w ∧
      ∀ j, j ∈ₘ w → i ∈ₘ j → ∀ f a, MapTo f w w → Get q j f → Get f i a → a ∈ₘ b) :
    ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → Get q i f := by
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w r
  obtain ⟨s,_,hs⟩ := Z.relation hp
    (fun e => Live (e (par q)) (e (par w)) (e sndV) (e fstV)) (by apply liveD)
  change ∀ i f, Get s i f ↔ i ∈ₘ w ∧ f ∈ₘ r ∧ Live q w f i at hs
  suffices h : ∃ f, MapTo f w w ∧ ∀ i, i ∈ₘ w → Get s i f by
    obtain ⟨f,hf,h⟩ := h
    refine ⟨f,hf,fun i hi => ?_⟩
    obtain ⟨l,g,hl,hil,hg,hq,hfg⟩ := ((hs i f).mp (h i hi)).2.2 i hi
    exact stable i g f hi hg hf (down l g hl hg hq i hil) (BM.ag_symm hfg)
  apply BM.branch Z hw
  · intro e he
    obtain ⟨z,hz,hzw⟩ := hw.1.1
    have eq := Z.uniqEmpty hz he
    subst z
    obtain ⟨f,hf,_⟩ := levels e hzw
    refine ⟨f,hf,(hs e f).mpr ⟨hzw,(hr _).mpr hf,?_⟩⟩
    intro n hn
    obtain ⟨j,hj⟩ := Z.succ n
    have hjw := hw.1.2 n j hn hj
    obtain ⟨g,hg,hq⟩ := levels j hjw
    exact ⟨j,g,hjw,BM.succ_hit hj,hg,hq,BM.ag_zero he f g⟩
  · intro i j f hi hj hf h
    obtain ⟨b,hb,hsmall⟩ := width i hi
    obtain ⟨g,hg,hl,hfg⟩ := live_step Z hw hi hj hf ((hs i f).mp h).2.2 hb hsmall
    exact ⟨g,hg,(hs j g).mpr ⟨hw.1.2 i j hi hj,(hr _).mpr hg,hl⟩,hfg⟩
  · intro l f hl hf h i hi j hj
    have sub : Sub j l := by
      intro k hk
      exact ((hj k).mp hk).elim (hw.transitive Z hl i hi k) (fun e => e.symm ▸ hi)
    refine (hs j f).mpr ⟨hw.1.2 i j (hw.closed Z hl i hi) hj,(hr _).mpr hf,?_⟩
    intro n hn
    obtain ⟨m,u,hm,hnm,hu,hq,hfu⟩ := ((hs l f).mp h).2.2 n hn
    exact ⟨m,u,hm,hnm,hu,hq,BM.ag_le hfu sub⟩
  · intro i f g hi hf hg h hfg
    exact (hs i g).mpr ⟨hi,(hr _).mpr hg,live_agree Z hw hi hf ((hs i f).mp h).2.2 hfg⟩

#check branch
#print axioms liveD
#print axioms live_agree
#print axioms live_step
#print axioms branch
end IU.SmallTests.Koenig
