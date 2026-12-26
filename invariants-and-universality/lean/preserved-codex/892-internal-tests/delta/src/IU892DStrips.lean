import IU892DRestrict
import IU892DEnvelopeCodes

/-! The first i clopen restrictions of an open sequence G, at
depths given by an internal function f. Every bound i belongs to the model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


def Strip (v a G f c i : M) : Prop := ∀ x, x ∈ₘ v ↔ x ∈ₘ a ∧
  ∀ j b n u, j ∈ₘ i → Get G j b → Get f j n → Core u b c n → x ∈ₘ u

theorem stripD {α : Type*} (v a G f c i : α) :
    D fun e : α → M => Strip (e v) (e a) (e G) (e f) (e c) (e i) := by
  unfold Strip
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.all; apply D.all; apply D.all; apply D.all
  apply D.imp; apply D.atom; apply D.imp; apply D.Get; apply D.imp; apply D.Get
  apply D.imp; apply coreD; apply D.atom

theorem strip_exists (Z : ZF M) (a G f c i : M) : ∃ v, Strip v a G f c i :=
  Z.cut a (fun e => ∀ j b n u, j ∈ₘ e (param i) → Get (e (param G)) j b →
    Get (e (param f)) j n → Core u b (e (param c)) n → e arg ∈ₘ u)
    (by apply D.all; apply D.all; apply D.all; apply D.all
        apply D.imp; apply D.atom; apply D.imp; apply D.Get; apply D.imp; apply D.Get
        apply D.imp; apply coreD; apply D.atom)

theorem Strip.sub (hv : Strip v a G f c i) : Sub v a :=
  fun x h => ((hv x).mp h).1

theorem Strip.agree (hf : MapTo f w w) (hg : MapTo g w w) (h : AgreeBefore f g i)
    (hv : Strip v a G f c i) : Strip v a G g c i := by
  intro x
  rw [hv x]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro ht j b n u hj hb hn hu
    obtain ⟨m,hm⟩ := hf.total (hg.1.domain hn)
    have eq := h j hj m n hm hn
    exact ht j b n u hj hb (eq ▸ hm) hu
  · intro ht j b n u hj hb hn hu
    obtain ⟨m,hm⟩ := hg.total (hf.1.domain hn)
    have eq := h j hj n m hn hm
    exact ht j b n u hj hb (eq.symm ▸ hm) hu

theorem Strip.antitone (hv : Strip v a G f c i) (hu : Strip u a G f c j) (h : Sub i j) :
    Sub u v := by
  intro x hx
  obtain ⟨ha,hx⟩ := (hu x).mp hx
  exact (hv x).mpr ⟨ha,fun k b n y hk => hx k b n y (h _ hk)⟩

theorem Strip.zero (Z : ZF M) (hv : Strip v a G f c i) (hi : EmptySet i) : v = a :=
  Z.ext fun x => ⟨hv.sub x,fun h => (hv x).mpr ⟨h,fun t _ _ _ ht => (hi t ht).elim⟩⟩

theorem Strip.next (Z : ZF M) (hG : Graph G w) (hf : MapTo f w w)
    (hv : Strip v a G f c i) (ht : Strip t a G f c j) (hj : Succ j i)
    (hb : Get G i b) (hn : Get f i n) (hu : Core u b c n) : Cap t v u := by
  intro x
  constructor
  · intro hx
    exact ⟨hv.antitone ht (BM.succ_le hj) _ hx,
      ((ht x).mp hx).2 i b n u (BM.succ_hit hj) hb hn hu⟩
  · rintro ⟨hx,hxu⟩
    obtain ⟨hxa,hx⟩ := (hv x).mp hx
    refine (ht x).mpr ⟨hxa,?_⟩
    intro l b' n' u' hl hb' hn' hu'
    rcases (hj l).mp hl with h|rfl
    · exact hx l b' n' u' h hb' hn' hu'
    have eb := hG.2.2 _ _ _ hb' hb
    have en := hf.single hn' hn
    subst b' n'
    have eu : u' = u := Z.ext fun y => (hu' y).trans (hu y).symm
    exact eu.symm ▸ hxu

theorem Strip.closed (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w) (hG : Graph G w)
    (hf : MapTo f w w) (hi : i ∈ₘ w) (hv : Strip v c G f c i) : Closed v c w := by
  refine hw.induct Z (fun e => ∀ t, Strip t (e (param c)) (e (param G))
    (e (param f)) (e (param c)) (e arg) → Closed t (e (param c)) (e (param w)))
    (by apply D.all; apply D.imp; apply stripD; apply closedD) ?_ ?_ i hi v hv
  · intro l hl t ht
    change Strip t c G f c l at ht
    change Closed t c w
    rw [ht.zero Z hl]
    refine ⟨fun _ h => h,l,fun y => iff_of_false (hl y) (fun h => h.2 h.1),
      fun y h => (hl y h).elim,fun y h => (hl y h).elim⟩
  · intro m k hm hk ih t ht
    obtain ⟨z,hz⟩ := strip_exists Z c G f c m
    obtain ⟨s,hs⟩ := hG.2.1 m hm
    obtain ⟨n,hn⟩ := hf.total hm
    obtain ⟨u,hu⟩ := core_exists Z s c n
    obtain ⟨b,hb,hc'⟩ := hc
    have hcl := (hu.level Z hc').clopen Z hw hb hc' (hf.range hn)
    exact (hz.next Z hG hf ht hk hs hn hu).closed Z (ih z hz) ⟨hcl.1.1,hcl.2⟩

theorem Strip.borel (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w) (hG : Graph G w)
    (hf : MapTo f w w) (hi : i ∈ₘ w) (hv : Strip v a G f c i) (ha : BorelSet a c w) :
    BorelSet v c w := by
  obtain ⟨t,ht⟩ := strip_exists Z c G f c i
  refine Cap.borel Z ?_ ha (closed_borel Z hw hc (ht.closed Z hw hc hG hf hi))
  intro x
  rw [hv x,ht x]
  exact ⟨fun h => ⟨h.1,ha.1 _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

#print axioms Strip.borel
#print axioms Strip.closed
end DMeasure
end IU.SmallTests
