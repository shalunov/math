import IU892DBaireCat
import IU892DPairFinal
import IU892DPasteFlatten

/-! An actual internal sequence of meager sets admits one internal
meager bound. Determinacy selects a sequence of real codes for covers
by closed nowhere dense sets. The enumerations come from ZF. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
open Paste
universe u
variable {M : Type u} [L.Structure M] {w c A F s : M}

theorem cantor_baire_ZF (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hs : Word s w) (hm : MeagerIn A c w) :
    ∃ x, x ∈ₘ c ∧ Sub s x ∧ ¬ x ∈ₘ A := by
  obtain ⟨_,_,_,hW,hWr,_⟩ := Pairing.enumerations Z hw
  exact cantor_baire Z hw hc hW hWr hs hm

theorem meager_bound_seq (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hF : Graph F w) (hm : ∀ i b, Get F i b → MeagerIn b c w) :
    ∃ m, MeagerIn m c w ∧ ∀ i b, Get F i b → Sub b m := by
  obtain ⟨W,J,_,hW,hWr,hJ,hJr,_⟩ := Pairing.enumerations Z hw
  obtain ⟨p,hp⟩ := Z.product w c
  obtain ⟨r,_,hr⟩ := Z.relation hp (fun e =>
    Valid (e (par J)) (e (par W)) (e sndV) (e (par c)) (e (par w)) ∧
      ∀ b, Get (e (par F)) (e fstV) b → ∀ x, x ∈ₘ b →
        Inside (e (par J)) (e (par W)) (e sndV) (e (par c)) (e (par w)) x)
    (by
      apply D.conj; apply dValid; apply D.all; apply D.imp; apply D.Get
      apply D.all; apply D.imp; apply D.atom; apply dInside)
  change ∀ i y, Get r i y ↔ i ∈ₘ w ∧ y ∈ₘ c ∧ Valid J W y c w ∧
    ∀ b, Get F i b → ∀ x, x ∈ₘ b → Inside J W y c w x at hr
  obtain ⟨g,hg,he⟩ := choose_reals Z hw ad hc (A := r) (by
    intro i hi
    obtain ⟨b,hb⟩ := hF.2.1 i hi
    obtain ⟨y,hy,hv,hyb⟩ := real_cover Z hc (W := W) (J := J) ⟨hW,hWr⟩ ⟨hJ,hJr⟩ (hm i b hb)
    refine ⟨y,hy,(hr i y).mpr ⟨hi,hy,hv,?_⟩⟩
    intro b' hb'
    have e := hF.2.2 _ _ _ hb' hb
    subst b'
    exact hyb)
  have req (i y : M) (h : Get g i y) := ((hr i y).mp (he i y h)).2.2
  obtain ⟨m,hme,hcov⟩ := flatten Z (J := J) (W := W) ⟨hJ,hJr⟩ hg (fun i y h => (req i y h).1)
  refine ⟨m,hme,fun i b hb x hx => ?_⟩
  obtain ⟨y,hy⟩ := hg.total (hF.domain hb)
  exact hcov i y hy x ((req i y hy).2 b hb x hx)

theorem meager_seqUnion (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hF : Graph F w) (hm : ∀ i b, Get F i b → MeagerIn b c w)
    (h : SeqUnion A F w) : MeagerIn A c w := by
  obtain ⟨_,hme,hsub⟩ := meager_bound_seq Z hw ad hc hF hm
  apply hme.down
  intro x hx
  obtain ⟨i,b,_,hb,hxb⟩ := (h x).mp hx
  exact hsub i b hb x hxb

#check cantor_baire_ZF
#check meager_bound_seq
#check meager_seqUnion
#print axioms cantor_baire_ZF
#print axioms meager_bound_seq
#print axioms meager_seqUnion
end IU.SmallTests
