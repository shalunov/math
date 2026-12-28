import SpectrumDensity1773

/-! Ordinal order topology for the very same spectra, including the endpoint of the indexing interval. -/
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

open Order

theorem rank_spectrum (o : OrdinalSet D) (N L V : ZFSet.{u}) :
    siteSpectrum N D L V = closedSet (spectrum N L V D.rank) := by
  exact (congrArg (fun x => siteSpectrum N x L V) (rank_code o).symm).trans
    (spectrum_code N L V _)

theorem rank_points (o : OrdinalSet D) (C : Set (Set.Iic D.rank)) :
    closedSet C ∈ M ∧ ClosedCode M D (closedSet C) ↔
      closedSet C ∈ M ∧ IsClosed C ∧
        ∀ i ∈ C, ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) (ord Ordinal.omega0) := by
  rw [← points_iff,rank_code o]

theorem AtSelection.derived {Z : GroundZF M} {s : Input M D}
    (v : AtSelection Z D L V a b T E R s Q G) (o : OrdinalSet D) :
    spectrum (extension Q G) L V D.rank = accumulation (atSites D s.val) := by
  have e : siteSet (atSites D s.val) = s.val := by
    apply every_subset
    rw [rank_code o]
    exact s.property.2
  ext i
  have t : ord i.val ∈ through D := by
    have t : ord i.val ∈ through (ord D.rank) := through_iff.mpr ⟨i,rfl⟩
    rwa [rank_code o] at t
  rw [← set_decode,← rank_spectrum o,siteSpectrum,ZFSet.mem_sep,
    and_iff_right t,v.on_point _ t,← approaches_iff,e]

theorem CommonSpectrum.topological {Z : GroundZF M}
    (v : CommonSpectrum Z D L V a b T E I A R H K P)
    (o : OrdinalSet D) (g : ∀ s, Set (P s).Conditions) (gen : ∀ s, Generic (P s) (g s))
    (C : Set (Set.Iic D.rank)) :
    (∃ s, spectrum (extension (P s) (g s)) L V D.rank = C) ↔
      closedSet C ∈ M ∧ IsClosed C ∧
        ∀ i ∈ C, ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) (ord Ordinal.omega0) := by
  rw [← rank_points o,← (v.2.2.2 g gen).2.1]
  refine exists_congr fun s => ?_
  rw [rank_spectrum o]
  exact ⟨congrArg closedSet,closed_injective⟩

theorem CommonSpectrum.ladders {Z : GroundZF M}
    (v : CommonSpectrum Z D L V a b T E I A R H K P)
    (t : GroundData M D L V a b T E J X Y I A R H U K)
    (h : Hyp M D L) (C : Set (Set.Iic D.rank)) (cm : closedSet C ∈ M)
    (cl : IsClosed C) (cf : ∀ i ∈ C, ¬ AccPt i (Filter.principal C) →
      Cof M (ord i.val) (ord Ordinal.omega0)) :
    (∀ i ∈ C, 0 < i.val ∧ IsSuccLimit i.val) ∧
    ∃ F : System C, CodedSystem M F ∧ ReadsRows K F ∧
      ∃ s : Input M D, s.val = siteSet (unionSites F) ∧
        pair (closedSet C) s.val ∈ H ∧ pair s.val (closedSet C) ∈ R ∧
        ∀ G : Set (P s).Conditions, Generic (P s) G →
          LadderNames Z (P s) G F ∧ spectrum (extension (P s) G) L V D.rank = C ∧
          NamedSpectrum Z (P s) G D L V (closedSet C) := by
  have cc := (rank_points h.cf.1 C).mpr ⟨cm,cl,cf⟩
  constructor
  · intro i ic
    have lim := limit_code.mp (limits_only t.data.space h cc.2 ((set_decode _ _).mpr ic))
    exact ⟨lim.pos,lim⟩
  have e : Points D.rank (closedSet C) = C := Set.ext fun _ => set_decode C _
  have sys := v.2.1 _ ((t.ground.maps.closed _).mpr cc)
  rw [e] at sys
  obtain ⟨F,c,r,s,sites,sec,gr,k⟩ := sys
  refine ⟨F,c,r,s,sites,sec,gr,?_⟩
  intro G gen
  obtain ⟨names,spec,name⟩ := k G gen
  rw [rank_spectrum h.cf.1] at spec
  exact ⟨names,closed_injective spec,name⟩

end ClosedSites.Model.Preparation
end
