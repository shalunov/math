import SpectraRange1773

/-! On every product admitting generics through arbitrary conditions, possible and densely forced old spectra coincide and are exactly the values of the ground graph. -/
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

def AtCondition (Z : GroundZF M) (Q : InternalForcing M) (q : Q.Conditions)
    (D L V c : ZFSet.{u}) :=
  ∃ (hd : through D ∈ M) (hl : L ∈ M) (hv : V ∈ M) (hc : c ∈ M),
    Force Q q (four (Code.old Z Q hd) (Code.old Z Q hl)
      (Code.old Z Q hv) (Code.old Z Q hc)) (spectrumSentence (ground_space Q Z))

theorem atCondition_mono {Z : GroundZF M} {q r : Q.Conditions} (le : Q.le r q)
    (h : AtCondition Z Q q D L V c) : AtCondition Z Q r D L V c := by
  obtain ⟨hd,hl,hv,hc,f⟩ := h
  let i := Code.old Z Q hd
  let l := Code.old Z Q hl
  let v := Code.old Z Q hv
  let x := Code.old Z Q hc
  have hw : Names Q (four i l v x) :=
    ((Code.args_names v x).more l.inside l.hereditary).more i.inside i.hereditary
  exact ⟨hd,hl,hv,hc,force_mono Z _ hw le f⟩

def DenseRange (Z : GroundZF M) (D L V R : ZFSet.{u}) (P : Input M D → InternalForcing M) :=
  (∀ s c, (∃ p : (P s).Conditions, AtCondition Z (P s) p D L V c) ↔ pair s.val c ∈ R) ∧
  (∀ s c, (∀ p : (P s).Conditions, ∃ q, (P s).le q p ∧ AtCondition Z (P s) q D L V c) ↔
    pair s.val c ∈ R) ∧
  ∀ c, (∃ s, ∃ p : (P s).Conditions, AtCondition Z (P s) p D L V c) ↔
    c ∈ M ∧ ClosedCode M D c

theorem CommonSpectrum.dense {Z : GroundZF M}
    (v : CommonSpectrum Z D L V a b T E I A R H K P)
    (nonempty : ∀ s, Nonempty (P s).Conditions)
    (generic : ∀ s, ∀ p : (P s).Conditions, ∃ G, Generic (P s) G ∧ p ∈ G) :
    DenseRange Z D L V R P := by
  have eq (s) (G) (h : Generic (P s) G) (c) :
      NamedSpectrum Z (P s) G D L V c ↔ pair s.val c ∈ R := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,graph,name⟩ := (v.2.2.1 s G h).1
    exact (name c).trans (graph c).symm
  have back (s c) (p : (P s).Conditions) (h : AtCondition Z (P s) p D L V c) :
      pair s.val c ∈ R := by
    obtain ⟨G,g,hp⟩ := generic s p
    obtain ⟨hd,hl,hv,hc,e⟩ := h
    exact (eq s G g c).mp ⟨hd,hl,hv,hc,p,hp,e⟩
  have forward (s : Input M D) (c) (sc : pair s.val c ∈ R) (p : (P s).Conditions) :
      ∃ q, (P s).le q p ∧ AtCondition Z (P s) q D L V c := by
    obtain ⟨G,g,hp⟩ := generic s p
    obtain ⟨hd,hl,hv,hc,q,hq,e⟩ := (eq s G g c).mpr sc
    obtain ⟨r,_,rp,rq⟩ := g.directed hp hq
    exact ⟨r,rp,atCondition_mono rq ⟨hd,hl,hv,hc,e⟩⟩
  have possible (s c) : (∃ p, AtCondition Z (P s) p D L V c) ↔ pair s.val c ∈ R := by
    refine ⟨fun ⟨p,h⟩ => back s c p h,fun sc => ?_⟩
    obtain ⟨q,_,e⟩ := forward s c sc (Classical.choice (nonempty s))
    exact ⟨q,e⟩
  refine ⟨possible,?_,fun c => (exists_congr fun s => possible s c).trans (v.1 c)⟩
  intro s c
  refine ⟨fun h => ?_,forward s c⟩
  obtain ⟨q,_,e⟩ := h (Classical.choice (nonempty s))
  exact back s c q e

end ClosedSites.Model.Preparation
end
