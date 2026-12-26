import IU892MCategory
import IU892DMeasureLevels

/-! Increasing clopen exhaustion of an open subset of the model's
Cantor space. The entire sequence is one internal function. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {a c b w u n m v mu : M}

/-- At depth n take exactly those cylinders contained in the set. -/
def Core (u a c n : M) : Prop := ∀ x, x ∈ₘ u ↔ (x ∈ₘ c ∧ ∃ s, Graph s n ∧ Sub s x ∧
  ∀ y, y ∈ₘ c → Sub s y → y ∈ₘ a)

theorem coreD {α : Type*} (u a c n : α) :
    D fun e : α → M => Core (e u) (e a) (e c) (e n) := by
  unfold Core
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.ex; apply D.conj; apply D.Graph; apply D.conj; apply D.sub; apply D.all
  apply D.imp; apply D.atom; apply D.imp; apply D.sub; apply D.atom

theorem core_exists (Z : ZF M) (a c n : M) : ∃ u, Core u a c n :=
  Z.cut c (fun e => ∃ s, Graph s (e (param n)) ∧ Sub s (e arg) ∧
    ∀ y, y ∈ₘ e (param c) → Sub s y → y ∈ₘ e (param a)) (by
      apply D.ex; apply D.conj; apply D.Graph; apply D.conj; apply D.sub; apply D.all
      apply D.imp; apply D.atom; apply D.imp; apply D.sub; apply D.atom)

theorem Core.sub (hu : Core u a c n) : Sub u a := by
  intro x hx
  obtain ⟨hxc,_,_,hsx,h⟩ := (hu x).mp hx
  exact h x hxc hsx

theorem Core.level (Z : ZF M) (hc : PowerOf c w b) (hu : Core u a c n) :
    Level u c b n := by
  refine ⟨fun x hx => ((hu x).mp hx).1,fun s hs x y hx hy hsx hsy => ?_⟩
  obtain ⟨hxc,t,ht,htx,h⟩ := (hu x).mp hx
  have hts := prefixes_sub Z ht hs.1 ((hc x).mp hxc).1.2.2 htx hsx (fun _ i => i)
  exact (hu y).mpr ⟨hy,t,ht,fun p hp => hsy p (hts p hp),h⟩

theorem Core.mono (Z : ZF M) (hw : Omega w) (hc : PowerOf c w b)
    (hu : Core u a c n) (hv : Core v a c m) (hm : m ∈ₘ w) (hn : n ∈ₘ m) :
    Sub u v := by
  intro x hx
  obtain ⟨hxc,t,ht,htx,h⟩ := (hu x).mp hx
  have hx' := (hc x).mp hxc
  obtain ⟨s,hs,hsx⟩ := BM.restrict_script Z hx' (hw.closed Z hm)
  have hts := prefixes_sub Z ht hs.1 hx'.1.2.2 htx hsx (hw.transitive Z hm _ hn)
  exact (hv x).mpr ⟨hxc,s,hs.1,hsx,fun y hy hsy => h y hy (fun p hp => hsy p (hts p hp))⟩

theorem open_exhaustion (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (ha : OpenIn a c w) : ∃ f, Graph f w ∧ Increasing f ∧ SeqUnion a f w ∧
      ∀ n u, Get f n u → Core u a c n ∧ BorelSet u c w ∧ Clopen u c w := by
  obtain ⟨b,hb,hc⟩ := hc
  obtain ⟨s,hs⟩ := Z.borels c w
  obtain ⟨f,hf,he⟩ := Z.makeMap w s (fun e =>
    Core (e sndV) (e (par a)) (e (par c)) (e fstV)) (by apply coreD) (by
      intro n hn
      obtain ⟨u,hu⟩ := core_exists Z a c n
      refine ⟨u,⟨(hs _).mpr ((hu.level Z hc).borel Z hw hb hc hn),hu⟩,?_⟩
      rintro v ⟨_,hv⟩
      change Core v a c n at hv
      exact Z.ext fun x => (hv x).trans (hu x).symm)
  change ∀ n u, Get f n u → Core u a c n at he
  refine ⟨f,hf.1,?_,?_,fun n u hu => ⟨he n u hu,(hs _).mp (hf.range hu),
    ((he n u hu).level Z hc).clopen Z hw hb hc (hf.1.domain hu)⟩⟩
  · exact fun _ _ _ _ hij h₁ h₂ =>
      (he _ _ h₁).mono Z hw hc (he _ _ h₂) (hf.1.domain h₂) hij
  · intro x
    constructor
    · intro hx
      obtain ⟨t,⟨_,n,_,hn,ht⟩,htx,hop⟩ := ha.2 x hx
      obtain ⟨u,hu⟩ := hf.total hn
      exact ⟨n,u,hn,hu,(he n u hu x).mpr ⟨ha.1 x hx,t,ht.1,htx,hop⟩⟩
    · rintro ⟨n,u,_,hu,hx⟩
      exact (he n u hu).sub x hx

theorem open_borel (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (ha : OpenIn a c w) : BorelSet a c w := by
  obtain ⟨_,hf,_,hu,h⟩ := open_exhaustion Z hw hc ha
  exact BorelSet.seq hu hf (fun _ _ he => (h _ _ he).2.1)

def Closed (a c w : M) : Prop := Sub a c ∧ ∃ d, DiffSet d c a ∧ OpenIn d c w

theorem closed_borel (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (ha : Closed a c w) : BorelSet a c w := by
  obtain ⟨ha,d,hd,hop⟩ := ha
  refine (open_borel Z hw hc hop).diff (fun x => ?_)
  rw [hd x]
  exact ⟨fun hx => ⟨ha _ hx,fun h => h.2 hx⟩,fun h =>
    Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩⟩

/-- Every rational strictly below the measure of an open set is
already strictly below the measure of one closed subset. -/
theorem open_inner (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : OpenIn a c w) (i j : M) :
    PositiveAt mu a i j ↔ ∃ u, Sub u a ∧ Clopen u c w ∧ PositiveAt mu u i j := by
  constructor
  · intro h
    obtain ⟨r,hr,hrij⟩ := h
    obtain ⟨s,hs,_,hcut,_,_,_,hinc⟩ := hm
    obtain ⟨f,hf,hi,hu,he⟩ := open_exhaustion Z hw hc ha
    have hmap : MapTo f w s := ⟨hf,fun n u h => (hs u).mpr (he n u h).2.1⟩
    obtain ⟨n,u,hnu,hpos⟩ := (hinc f a i j hmap hi hu ((hcut _ _ hr).record hrij).1).mp
      ⟨r,hr,hrij⟩
    exact ⟨u,(he n u hnu).1.sub,(he n u hnu).2.2,hpos⟩
  · rintro ⟨u,hua,hu,hpos⟩
    exact Probability.mono Z hw hm (open_borel Z hw hc hu.1) (open_borel Z hw hc ha) hua hpos

#check open_exhaustion
#check open_borel
#check closed_borel
#check open_inner
#print axioms coreD
#print axioms core_exists
#print axioms Core.sub
#print axioms Core.level
#print axioms Core.mono
#print axioms open_exhaustion
#print axioms open_borel
#print axioms closed_borel
#print axioms open_inner
end DMeasure
end IU.SmallTests
