import CutsGround1773

/-! One sentence, with actual covering quantifiers, naming the entire valency spectrum. The satisfaction theorem uses the very same generic filter. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace ClosedSites.Model.Preparation
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Shared
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open scoped Classical
variable {M N D L V T E J X Y I A R H U K a b c i p r S : ZFSet.{u}} {δ : Ordinal.{u}}
variable {Q : InternalForcing M} {G : Set Q.Conditions}
variable {P : Input M D → InternalForcing M}

theorem cut_inside (W : Space M) (hl : L ∈ M) (hv : V ∈ M) (hi : i ∈ M) :
    cut L V i ∈ M := by
  have v := (two hi hl).cons hv
  obtain ⟨Z,zm,h⟩ := select W hl v (Test.someIn W (parameter v 1)
    (Test.someIn W (parameter v 2).up
      ((Test.edge W Slot.new.up Slot.new (parameter v 0).up.up).and
        (Test.mem input.up.up Slot.new))))
  have e : cut L V i = Z := ZFSet.ext fun _ => ZFSet.mem_sep.trans (h _).symm
  exact e.symm ▸ zm

def spectrumOn (N I L V : ZFSet.{u}) :=
  ZFSet.sep (fun p => Limit p ∧ MoreThanOne N .valency (cut L V p)) I

section
variable {Z : Type (u+1)} {ctx : Env N Z} {d l s t : Z → ZFSet.{u}} (W : Space N)
include W

def cutTest (hl : Slot ctx l) (hv : Slot ctx s) (hi : Slot ctx t) (hr : Slot ctx d) :
    Test ctx (fun v => d v = cut (l v) (s v) (t v)) := by
  apply ((Test.Sub W hr hl).and (Test.every W hl
    ((Test.mem Slot.new hr.up).iff (Test.someIn W hi.up (Test.someIn W hl.up.up
      ((Test.edge W Slot.new.up Slot.new hv.up.up.up).and
        (Test.mem Slot.new.up.up Slot.new))))))).iff_of
  intro v _
  constructor
  · rintro ⟨sub,k⟩
    exact ZFSet.ext fun x => ⟨fun h =>
      ZFSet.mem_sep.mpr ⟨sub _ h,(k _ (sub _ h)).mp h⟩,
      fun h => (k _ (ZFSet.mem_sep.mp h).1).mpr (ZFSet.mem_sep.mp h).2⟩
  intro e
  dsimp only at e ⊢
  rw [e]
  exact ⟨fun _ h => (ZFSet.mem_sep.mp h).1,fun _ h => ZFSet.mem_sep.trans (and_iff_right h)⟩

def pluralTest (hr : Slot ctx d) :
    Test ctx (fun v => MoreThanOne N .valency (d v)) :=
  Test.all (Test.all ((Test.Covers W .valency hr.up.up Slot.new.up Slot.new).imp
    (Test.someIn W Slot.new.up (Test.someIn W Slot.new.up.up (Test.eq Slot.new.up Slot.new).not))))

def memberTest (hl : Slot ctx l) (hv : Slot ctx s) (hi : Slot ctx t) :
    Test ctx (fun v => Limit (t v) ∧ MoreThanOne N .valency (cut (l v) (s v) (t v))) := by
  apply (Test.Limit W hi).and
  apply ((cutTest W hl.up hv.up hi.up Slot.new).and (pluralTest W Slot.new)).ex.iff_of
  intro v h
  have m := cut_inside W (hl.inside h) (hv.inside h) (hi.inside h)
  exact ⟨fun ⟨_,_,e,k⟩ => by dsimp only at e k; exact e ▸ k,fun k => ⟨_,m,rfl,k⟩⟩

def spectrumTest (hi : Slot ctx d) (hl : Slot ctx l) (hv : Slot ctx s) (hx : Slot ctx t) :
    Test ctx (fun v => t v = spectrumOn N (d v) (l v) (s v)) := by
  apply ((Test.Sub W hx hi).and (Test.every W hi
    ((Test.mem Slot.new hx.up).iff (memberTest W hl.up hv.up Slot.new)))).iff_of
  intro v _
  constructor
  · rintro ⟨sub,k⟩
    exact ZFSet.ext fun x => ⟨fun h =>
      ZFSet.mem_sep.mpr ⟨sub _ h,(k _ (sub _ h)).mp h⟩,
      fun h => (k _ (ZFSet.mem_sep.mp h).1).mpr (ZFSet.mem_sep.mp h).2⟩
  intro e
  dsimp only at e ⊢
  rw [e]
  exact ⟨fun _ h => (ZFSet.mem_sep.mp h).1,fun _ h => ZFSet.mem_sep.trans (and_iff_right h)⟩
end

def spectrumSentence (W : Space M) :=
  (spectrumTest W (arg M 0) (arg M 1) (arg M 2) (arg M 3)).code

theorem sentence_absolute (W : Space M) (Z : Space N) :
    spectrumSentence W = spectrumSentence Z := rfl

theorem sentence_meaning (W : Space M) (Z : Space N) {v : Nat → ZFSet.{u}} (hv : Params N v) :
    Holds N v (spectrumSentence W) ↔ v 3 = spectrumOn N (v 0) (v 1) (v 2) := by
  rw [sentence_absolute W Z]
  exact (spectrumTest Z (arg N 0) (arg N 1) (arg N 2) (arg N 3)).sound v hv

def four (a b c d : Code Q) : Nat → ZFSet.{u} := push a.raw (triple b c d)

theorem forced_spectrum (B : GroundZF M) (gen : Generic Q G) (i l v c : Code Q) :
    c.get G = spectrumOn (extension Q G) (i.get G) (l.get G) (v.get G) ↔
      ∃ p ∈ G, Force Q p (four i l v c) (spectrumSentence (ground_space Q B)) := by
  have hw : Names Q (four i l v c) :=
    ((Code.args_names v c).more l.inside l.hereditary).more i.inside i.hereditary
  have hv : Params (extension Q G) (fun k => val Q G (four i l v c k)) :=
    fun k => (mem_extension Q G _).mpr ⟨_,(hw k).1,(hw k).2,rfl⟩
  exact (sentence_meaning _ (generic_space B gen) hv).symm.trans (forcing_truth B gen _ hw)

def NamedSpectrum (B : GroundZF M) (Q : InternalForcing M) (G : Set Q.Conditions)
    (D L V X : ZFSet.{u}) :=
  ∃ (hd : through D ∈ M) (hl : L ∈ M) (hv : V ∈ M) (hx : X ∈ M),
    ∃ p ∈ G, Force Q p (four (Code.old B Q hd) (Code.old B Q hl)
      (Code.old B Q hv) (Code.old B Q hx)) (spectrumSentence (ground_space Q B))

theorem named_iff (B : GroundZF M) (gen : Generic Q G) (hd : D ∈ M) (hl : L ∈ M) (hv : V ∈ M) :
    NamedSpectrum B Q G D L V X ↔ X ∈ M ∧ siteSpectrum (extension Q G) D L V = X := by
  have hm := through_mem (ground_space Q B) hd
  have eq (hx : X ∈ M) :
      X = siteSpectrum (extension Q G) D L V ↔
      ∃ p ∈ G, Force Q p (four (Code.old B Q hm) (Code.old B Q hl)
        (Code.old B Q hv) (Code.old B Q hx)) (spectrumSentence (ground_space Q B)) := by
    have t := forced_spectrum B gen (Code.old B Q hm) (Code.old B Q hl)
      (Code.old B Q hv) (Code.old B Q hx)
    rw [Code.old_get B hx gen,Code.old_get B hm gen,Code.old_get B hl gen,Code.old_get B hv gen] at t
    exact t
  exact ⟨fun ⟨_,_,_,hx,e⟩ => ⟨hx,((eq hx).mpr e).symm⟩,
    fun ⟨hx,e⟩ => ⟨hm,hl,hv,hx,(eq hx).mp e.symm⟩⟩

end ClosedSites.Model.Preparation
end
