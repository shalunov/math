import IU892DAtomCodes
import IU892DIsolate

/-! The actual set of non-null singletons is internally
countable, hence Borel. No diffuse-law assumption is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


open Paste

theorem countable_borel (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (ha : Sub a c) (hcnt : CountableIn a w) : BorelSet a c w := by
  obtain ⟨f,hf,hinj⟩ := hcnt
  obtain ⟨s,hs⟩ := Z.borels c w
  obtain ⟨g,hg,he⟩ := Z.makeMap w s (fun e => ∀ x, x ∈ₘ e sndV ↔
      (x ∈ₘ e (par a) ∧ Get (e (par f)) x (e fstV)))
    (by apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.Get) (by
      intro i _
      obtain ⟨v,hv⟩ := Z.cut a (fun e => Get (e (param f)) (e arg) (e (param i))) (by apply D.Get)
      change ∀ x, x ∈ₘ v ↔ x ∈ₘ a ∧ Get f x i at hv
      refine ⟨v,⟨(hs _).mpr ?_,hv⟩,fun t h => Z.ext fun x => (h.2 x).trans (hv x).symm⟩
      by_cases h : ∃ x, x ∈ₘ v
      · obtain ⟨x,hx⟩ := h
        obtain ⟨hxa,hxi⟩ := (hv x).mp hx
        exact closed_borel Z hw hc (singleton_closed Z hw hc (ha x hxa)
          (fun y => ⟨fun hy => hinj _ _ _ ((hv y).mp hy).2 hxi,fun eq => eq.symm ▸ hx⟩))
      · have hz : EmptySet v := fun x hx => h ⟨x,hx⟩
        have hb : BorelSet c c w := ⟨fun _ e => e,fun _ e => e.1.2.1⟩
        exact hb.diff (fun x => iff_of_false (hz x) (fun p => p.2 p.1)))
  change ∀ i v, Get g i v → ∀ x, x ∈ₘ v ↔ x ∈ₘ a ∧ Get f x i at he
  refine BorelSet.seq ?_ hg.1 (fun _ _ h => (hs _).mp (hg.range h))
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := hf.total hx
    obtain ⟨v,hv⟩ := hg.total (hf.range hi)
    exact ⟨i,v,hf.range hi,hv,(he i v hv x).mpr ⟨hx,hi⟩⟩
  · rintro ⟨i,v,_,hv,hx⟩
    exact ((he i v hv x).mp hx).1

def PointMasses (a mu c w : M) : Prop := ∀ x, x ∈ₘ a ↔
  (x ∈ₘ c ∧ ∃ t, Singleton t x ∧ ¬ NullBorel mu t c w)

theorem pointMassesD {α : Type*} (a mu c w : α) :
    D fun e : α → M => PointMasses (e a) (e mu) (e c) (e w) := by
  unfold PointMasses
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.ex; apply D.conj; apply D.Singleton; apply D.neg; apply D.NullBorel

theorem point_masses (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) :
    ∃ a b, PointMasses a mu c w ∧ CountableIn a w ∧ BorelSet a c w ∧
      DiffSet b c a ∧ BorelSet b c w ∧ ∀ x s, x ∈ₘ b → Singleton s x → NullBorel mu s c w := by
  obtain ⟨a,ha⟩ := Z.cut c (fun e => ∃ t, Singleton t (e arg) ∧
      ¬ NullBorel (e (param mu)) t (e (param c)) (e (param w)))
    (by apply D.ex; apply D.conj; apply D.Singleton; apply D.neg; apply D.NullBorel)
  change PointMasses a mu c w at ha
  have hac : Sub a c := fun x h => ((ha x).mp h).1
  obtain ⟨W,J,_,hW,eW,hJ,eJ,_⟩ := Pairing.enumerations Z hw
  have hj : ListsPairs J w := ⟨hJ,eJ⟩
  have cnt : CountableIn a w := by
    refine countable_of_isolating_codes (mu := mu) Z hw hj ⟨hW,eW⟩ hac ?_
    intro x hx
    obtain ⟨hxc,t,ht,hpos⟩ := (ha x).mp hx
    have ht' := closed_borel Z hw hc (singleton_closed Z hw hc hxc ht)
    have hit : ∃ d, d ∈ₘ w ∧ ¬ Budget mu t d := by
      by_contra h
      exact hpos (null_of_budgets Z hw hm ht' (fun d hd _ =>
        Classical.byContradiction fun hn => h ⟨d,hd,hn⟩))
    obtain ⟨d,hd,hn⟩ := hit
    obtain ⟨s,hs,hsx,hu⟩ := isolate Z hw hc hm hxc hd
    obtain ⟨i,hi⟩ := (eW s).mpr hs
    obtain ⟨k,hk⟩ := hj.hit Z (hW.domain hi) hd
    exact ⟨k,i,d,s,t,hk,hi,hsx,ht,hn,hu⟩
  have hbor := countable_borel Z hw hc hac cnt
  obtain ⟨b,hb⟩ := Z.diff c a
  refine ⟨a,b,ha,cnt,hbor,hb,hbor.diff hb,?_⟩
  intro x s hx hs
  obtain ⟨hxc,hxa⟩ := (hb x).mp hx
  exact Classical.byContradiction fun hn => hxa ((ha x).mpr ⟨hxc,s,hs,hn⟩)

#check countable_borel
#check point_masses
#print axioms countable_borel
#print axioms point_masses
end DMeasure
end IU.SmallTests
