import ClosedReflection1773

/-! Both directions at every supplied filter, exact equality for any entire family of generics, and equality over all extensions whenever each factor has a generic. -/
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

/-- The ground graph has a value even before a filter is chosen. Every generic
over the fixed product for s realizes that same value. -/
def CommonSpectrum (Z : GroundZF M) (D L V a b T E I A R H K : ZFSet.{u})
    (P : Input M D → InternalForcing M) :=
  (∀ c, (∃ s : Input M D, pair s.val c ∈ R) ↔ c ∈ M ∧ ClosedCode M D c) ∧
  (∀ c ∈ A, ∃ F : System (Points D.rank c), CodedSystem M F ∧ ReadsRows K F ∧
    ∃ s : Input M D, s.val = siteSet (unionSites F) ∧ pair c s.val ∈ H ∧ pair s.val c ∈ R ∧
      ∀ G : Set (P s).Conditions, Generic (P s) G →
        LadderNames Z (P s) G F ∧ siteSpectrum (extension (P s) G) D L V = c ∧
        NamedSpectrum Z (P s) G D L V c) ∧
  (∀ s, ∀ G : Set (P s).Conditions, Generic (P s) G →
    AtSelection Z D L V a b T E R s (P s) G ∧
    Old Z (P s) G K ∧ Old Z (P s) G H ∧ Old Z (P s) G R ∧
    (∀ c, ClosedCode M D c ↔ ClosedCode (extension (P s) G) D c) ∧
    (∀ c ∈ A, ∀ p ∈ c, Limit p)) ∧
  ∀ G : ∀ s, Set (P s).Conditions, (∀ s, Generic (P s) (G s)) →
    ActualRange Z D L V a b T E I A R H P G ∧
    (∀ c, (∃ s, siteSpectrum (extension (P s) (G s)) D L V = c) ↔
      c ∈ M ∧ ClosedCode M D c) ∧
    (∀ c, (∃ s, NamedSpectrum Z (P s) (G s) D L V c) ↔ c ∈ M ∧ ClosedCode M D c)

theorem ground_to_common (Z : GroundZF M) (h : Hyp M D L)
    (t : GroundData M D L V a b T E J X Y I A R H U K)
    (run : ∀ s, ∀ G : Set (P s).Conditions, Generic (P s) G →
      ¬ Forbidden Z (P s) G ∧ Display (extension (P s) G) D V (selected D L T s.val)) :
    CommonSpectrum Z D L V a b T E I A R H K P := by
  have m := t.ground.maps
  have read (s) (G) (gen : Generic (P s) G) :=
    at_selection Z h t s gen (run s G gen).1 (run s G gen).2
  refine ⟨t.ground_range.1,?_,?_,?_⟩
  · intro c ca
    obtain ⟨F,sys,rows,e,r⟩ := t.ground_range.2 c ca
    have si := (pair_mem_prod.mp (m.section_fn.1 e)).2
    let s : Input M D := ⟨_,(m.choices.2 _).mp si⟩
    refine ⟨F,sys,rows,s,rfl,e,r,?_⟩
    intro G gen
    obtain ⟨_,_,_,_,_,_,_,_,_,_,graph,name⟩ := read s G gen
    have eq := (graph _).mp r
    have hd : ord D.rank ∈ M := by rw [rank_code h.cf.1]; exact h.index
    have cc : c ∈ M ∧ ClosedCode M (ord D.rank) c := by
      rw [rank_code h.cf.1]
      exact (m.closed _).mp ca
    have hc : GroundClosed M (Points D.rank c) :=
      ground_code.mpr ((encode_points cc.2.1).symm ▸ cc)
    exact ⟨read_ladders Z gen hd hc F sys,eq,(name _).mpr eq⟩
  · intro s G gen
    obtain ⟨km,hm,rm,_⟩ := t.read h.cf.1 Z gen
    have v := read s G gen
    exact ⟨v,km,hm,rm,fun _ => closed_absolute t.data.space h v.1,
      fun _ ca _ pc => limits_only t.data.space h ((m.closed _).mp ca).2 pc⟩
  intro G gen
  have full := actual_range Z h t.data t.index t.first m P G gen
    (fun s => (run s _ (gen s)).1) (fun s => (run s _ (gen s)).2)
  refine ⟨full,full.2.2.1,?_⟩
  intro c
  refine (exists_congr fun s => ?_).trans (full.2.2.1 c)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,name⟩ := read s _ (gen s)
  exact name c

def RealizedSpectrum (Z : GroundZF M) (D L V : ZFSet.{u})
    (P : Input M D → InternalForcing M) :=
  (∃ G : ∀ s, Set (P s).Conditions, ∀ s, Generic (P s) (G s)) ∧
  (∀ c, (∃ s, ∃ G : Set (P s).Conditions, Generic (P s) G ∧
      siteSpectrum (extension (P s) G) D L V = c) ↔ c ∈ M ∧ ClosedCode M D c) ∧
  (∀ c, (∃ s, ∃ G : Set (P s).Conditions, Generic (P s) G ∧
      NamedSpectrum Z (P s) G D L V c) ↔ c ∈ M ∧ ClosedCode M D c)

theorem CommonSpectrum.realized {Z : GroundZF M}
    (v : CommonSpectrum Z D L V a b T E I A R H K P)
    (avail : ∀ s, ∃ G : Set (P s).Conditions, Generic (P s) G) :
    RealizedSpectrum Z D L V P := by
  choose G gen using avail
  obtain ⟨_,actual,named⟩ := v.2.2.2 G gen
  refine ⟨⟨G,gen⟩,?_,?_⟩
  · intro c
    constructor
    · rintro ⟨s,g,h,rfl⟩
      obtain ⟨_,_,_,_,_,_,_,m,closed,_⟩ := (v.2.2.1 s g h).1
      exact ⟨m,closed⟩
    intro h
    obtain ⟨s,e⟩ := (actual _).mpr h
    exact ⟨s,G s,gen s,e⟩
  intro c
  constructor
  · rintro ⟨s,g,h,k⟩
    obtain ⟨_,_,_,_,_,_,_,m,closed,_,_,name⟩ := (v.2.2.1 s g h).1
    exact (name _).mp k ▸ And.intro m closed
  intro h
  obtain ⟨s,e⟩ := (named _).mpr h
  exact ⟨s,G s,gen s,e⟩

theorem RealizedSpectrum.topological {Z : GroundZF M}
    {P : Input M (ord δ) → InternalForcing M} (v : RealizedSpectrum Z (ord δ) L V P)
    (C : Set (Set.Iic δ)) :
    (∃ s, ∃ G : Set (P s).Conditions, Generic (P s) G ∧
      spectrum (extension (P s) G) L V δ = C) ↔
      closedSet C ∈ M ∧ IsClosed C ∧ ∀ i ∈ C,
        ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) (ord Ordinal.omega0) := by
  rw [← points_iff,← v.2.1]
  refine exists_congr fun s => exists_congr fun G => and_congr_right fun _ => ?_
  rw [spectrum_code]
  exact ⟨congrArg closedSet,closed_injective⟩

end ClosedSites.Model.Preparation
end
