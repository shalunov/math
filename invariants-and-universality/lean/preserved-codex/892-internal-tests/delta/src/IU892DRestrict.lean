import IU892DMeasureLimits
import IU892DBranch

/-! Intersect an internal Borel set with a single clopen approximation
of an open superset, retaining a prescribed strict rational test. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


def Cap (v a b : M) : Prop := ∀ x, x ∈ₘ v ↔ x ∈ₘ a ∧ x ∈ₘ b

theorem capD {α : Type*} (v a b : α) : D fun e : α → M => Cap (e v) (e a) (e b) := by
  unfold Cap
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.atom

theorem cap_exists (Z : ZF M) (a b : M) : ∃ v, Cap v a b :=
  Z.cut a (fun e => e arg ∈ₘ e (param b)) (by apply D.atom)

theorem Cap.borel (Z : ZF M) (hv : Cap v a b) (ha : BorelSet a c w) (hb : BorelSet b c w) :
    BorelSet v c w := by
  obtain ⟨t,ht⟩ := Z.diff c b
  refine ha.relative_diff Z (hb.diff ht) ?_
  intro x
  rw [hv x, ht x]
  exact ⟨fun h => ⟨h.1,fun k => k.2 h.2⟩,fun h => ⟨h.1,
    Classical.byContradiction fun hn => h.2 ⟨ha.1 _ h.1,hn⟩⟩⟩

theorem Cap.closed (Z : ZF M) (hv : Cap v a b) (ha : Closed a c w) (hb : Closed b c w) :
    Closed v c w := by
  obtain ⟨ha,s,hs,hso⟩ := ha
  obtain ⟨_,t,ht,hto⟩ := hb
  obtain ⟨r,hr⟩ := Z.join s t
  refine ⟨fun x h => ha x ((hv x).mp h).1,r,?_,?_,?_⟩
  · intro x
    rw [hr x, hs x, ht x, hv x]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,fun k => h.2 k.1⟩
      · exact ⟨h.1,fun k => h.2 k.2⟩
    · rintro ⟨h,h'⟩
      by_cases hx : x ∈ₘ a
      · exact .inr ⟨h,fun k => h' ⟨hx,k⟩⟩
      · exact .inl ⟨h,hx⟩
  · exact fun x h => ((hr x).mp h).elim (hso.1 x) (hto.1 x)
  · intro x hx
    rcases (hr x).mp hx with h|h
    · obtain ⟨p,hp,hpx,all⟩ := hso.2 x h
      exact ⟨p,hp,hpx,fun y hy k => (hr y).mpr (.inl (all y hy k))⟩
    · obtain ⟨p,hp,hpx,all⟩ := hto.2 x h
      exact ⟨p,hp,hpx,fun y hy k => (hr y).mpr (.inr (all y hy k))⟩

theorem retain_inside_open (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : BorelSet a c w) (hb : OpenIn b c w) (hab : Sub a b)
    (h : PositiveAt mu a i j) :
    ∃ n u v, n ∈ₘ w ∧ Core u b c n ∧ Cap v a u ∧ PositiveAt mu v i j := by
  obtain ⟨f,hf,hinc,hun,hh⟩ := open_exhaustion Z hw hc hb
  obtain ⟨s,hs,_,hcut,_,_,_,hcont⟩ := hm
  obtain ⟨g,hg,he⟩ := Z.makeMap w s (fun e => ∃ u, Get (e (par f)) (e fstV) u ∧
    Cap (e sndV) (e (par a)) u) (by apply D.ex; apply D.conj; apply D.Get; apply capD) (by
      intro n hn
      obtain ⟨u,hu⟩ := hf.2.1 _ hn
      obtain ⟨v,hv⟩ := cap_exists Z a u
      refine ⟨v,⟨(hs _).mpr (hv.borel Z ha (hh n u hu).2.1),u,hu,hv⟩,?_⟩
      rintro v' ⟨_,u',hu',hv'⟩
      have eq := hf.2.2 _ _ _ hu' hu
      subst u'
      exact Z.ext fun y => (hv' y).trans (hv y).symm)
  change ∀ n v, Get g n v → ∃ u, Get f n u ∧ Cap v a u at he
  have hginc : Increasing g := by
    intro n m x y hnm hx hy z hz
    obtain ⟨u,hu,hxu⟩ := he n x hx
    obtain ⟨v,hv,hyv⟩ := he m y hy
    obtain ⟨hza,hzu⟩ := (hxu z).mp hz
    exact (hyv z).mpr ⟨hza,hinc n m _ _ hnm hu hv z hzu⟩
  have hgun : SeqUnion a g w := by
    intro y
    constructor
    · intro hy
      obtain ⟨n,u,hn,hu,hyu⟩ := (hun y).mp (hab _ hy)
      obtain ⟨v,hv⟩ := hg.total hn
      obtain ⟨u',hu',hvu⟩ := he n v hv
      have eq := hf.2.2 _ _ _ hu' hu
      subst u'
      exact ⟨n,v,hn,hv,(hvu y).mpr ⟨hy,hyu⟩⟩
    · rintro ⟨n,v,_,hv,hy⟩
      obtain ⟨_,_,hc'⟩ := he n v hv
      exact ((hc' y).mp hy).1
  obtain ⟨r,hr,hr'⟩ := h
  obtain ⟨n,v,hv,hv'⟩ := (hcont g a i j hg hginc hgun ((hcut _ _ hr).record hr').1).mp
    ⟨r,hr,hr'⟩
  obtain ⟨u,hu,hvu⟩ := he n v hv
  exact ⟨n,u,v,hf.domain hu,(hh n u hu).1,hvu,hv'⟩

#check retain_inside_open
#print axioms retain_inside_open
end DMeasure
end IU.SmallTests
