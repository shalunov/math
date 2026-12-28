import IU4102ReferenceAgreement
import IU4102InternalTests
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p t F₀ J k x S : V}

/-- Compare two actual tapes by every member of the internal family. -/
def TapeSpectrum (p t F₀ J k x y : V) : Prop :=
  ∀ i f b D E, val F₀ i f → val J i b → val p x D → val p y E →
    (Observed t f D E ↔ le b k)

def tapeSpectrumF (p t F₀ J k x y : Nat) : F :=
  .all (.all (.all (.all (.all
    (.imp (valF (F₀+5) 4 3) (.imp (valF (J+5) 4 2)
    (.imp (valF (p+5) (x+5) 1) (.imp (valF (p+5) (y+5) 0)
    (iffF (observedF (t+5) 3 1 0) (alt (.mem 2 (k+5)) (.eq 2 (k+5))))))))))))

theorem tapeSpectrumS (s : Nat → V) (p t F₀ J k x y : Nat) :
    sat (tapeSpectrumF p t F₀ J k x y) s ↔
      TapeSpectrum (s p) (s t) (s F₀) (s J) (s k) (s x) (s y) := by
  simp only [tapeSpectrumF,TapeSpectrum,sat,valS,iffS,observedS,orS,le,push]

/-- The test may depend on the rank and the fixed first tape. -/
def SpectrumSection (w S p t F₀ J k x : V) : Prop :=
  ∃ T, RealTests w T ∧ ∀ l y, maps l w w → Passes w T l →
    FixedHead w x S l y → TapeSpectrum p t F₀ J k x y

def spectrumSectionF (w S p t F₀ J k x : Nat) : F :=
  ex (both (internalRealTestsF (w+1) 0) (.all (.all
    (.imp (mapsF 1 (w+3) (w+3)) (.imp (internalPassesF (w+3) 2 1)
    (.imp (fixedHeadF (w+3) (x+3) (S+3) 1 0)
    (tapeSpectrumF (p+3) (t+3) (F₀+3) (J+3) (k+3) (x+3) 0)))))))

theorem spectrumSectionS (s : Nat → V) (w S p t F₀ J k x : Nat) :
    sat (spectrumSectionF w S p t F₀ J k x) s ↔
      SpectrumSection (s w) (s S) (s p) (s t) (s F₀) (s J) (s k) (s x) := by
  simp only [spectrumSectionF,SpectrumSection,exS,andS,internalRealTestsS,sat,mapsS,
    internalPassesS,fixedHeadS,tapeSpectrumS,push]

def RankedSection (w I z o N p t F₀ J k x : V) : Prop :=
  ∃ S, (∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧ SpectrumSection w S p t F₀ J k x

def rankedSectionF (w I z o N p t F₀ J k x : Nat) : F :=
  ex (both (.all (iffF (.mem 0 1) (both (.mem 0 (w+2))
    (headMaskF (w+2) (I+2) (z+2) (o+2) (N+2) (k+2) 0))))
    (spectrumSectionF (w+1) 0 (p+1) (t+1) (F₀+1) (J+1) (k+1) (x+1)))

theorem rankedSectionS (s : Nat → V) (w I z o N p t F₀ J k x : Nat) :
    sat (rankedSectionF w I z o N p t F₀ J k x) s ↔
      RankedSection (s w) (s I) (s z) (s o) (s N) (s p) (s t) (s F₀) (s J) (s k) (s x) := by
  simp only [rankedSectionF,RankedSection,exS,andS,sat,iffS,headMaskS,spectrumSectionS,push]

theorem SpectrumSection.target (H : ZF V) (sect : SpectrumSection w S p t F₀ J k x) :
    ∃ U : V, (∃ T, RealTests w T ∧ ∀ l b, maps l w w → Passes w T l →
      FixedHead w x S l b → b ∈ U) ∧ ∀ b, b ∈ U → TapeSpectrum p t F₀ J k x b := by
  obtain ⟨R,hr⟩ := graphSpace H w w
  obtain ⟨U,hU⟩ := sep H R (TapeSpectrum p t F₀ J k x) (tapeSpectrumF 1 2 3 4 5 6 0)
    (push p (push t (push F₀ (push J (push k fun _ => x)))))
    (by intro; simp only [tapeSpectrumS,push])
  obtain ⟨T,tt,read⟩ := sect
  exact ⟨U,⟨T,tt,fun l b gl pass hd =>
    (hU b).mpr ⟨(hr b).mpr hd.1,read l b gl pass hd⟩⟩,fun b hb => ((hU b).mp hb).2⟩

#print axioms rankedSectionS
#print axioms SpectrumSection.target
end IU4102.Native
