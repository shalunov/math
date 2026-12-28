import SpectrumTopology1773

/-! The range both for a simultaneous choice of generics and across all actual extensions.  The section is chosen before any generic is specified. -/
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

def Criterion (M : ZFSet.{u}) (C : Set (Set.Iic δ)) :=
  closedSet C ∈ M ∧ IsClosed C ∧
    ∀ i ∈ C, ¬ AccPt i (Filter.principal C) → Cof M (ord i.val) (ord Ordinal.omega0)

def AllSelections (Z : GroundZF M) (D L V T R H K : ZFSet.{u})
    (P : Input M D → InternalForcing M) :=
  (∀ s, ∀ G : Set (P s).Conditions, Generic (P s) G →
    let N := extension (P s) G
    let C := spectrum N L V D.rank
    Values N L V (selected D L T s.val) (atSites D s.val) ∧
    C = accumulation (atSites D s.val) ∧ Criterion M C ∧
    (∀ i : Set.Iic D.rank, i ∈ C ↔ Approaches s.val (ord i.val))) ∧
  (∀ C : Set (Set.Iic D.rank), Criterion M C →
    (∀ i ∈ C, 0 < i.val ∧ IsSuccLimit i.val) ∧
    ∃ F : System C, CodedSystem M F ∧ ReadsRows K F ∧
      ∃ s : Input M D, s.val = siteSet (unionSites F) ∧
        pair (closedSet C) s.val ∈ H ∧ pair s.val (closedSet C) ∈ R ∧
        ∀ G : Set (P s).Conditions, Generic (P s) G →
          LadderNames Z (P s) G F ∧ spectrum (extension (P s) G) L V D.rank = C ∧
          NamedSpectrum Z (P s) G D L V (closedSet C)) ∧
  ∀ g : ∀ s, Set (P s).Conditions, (∀ s, Generic (P s) (g s)) →
    ∀ C : Set (Set.Iic D.rank), (∃ s, spectrum (extension (P s) (g s)) L V D.rank = C) ↔
      Criterion M C

def Realizations (Z : GroundZF M) (D L V R : ZFSet.{u})
    (P : Input M D → InternalForcing M) :=
  DenseRange Z D L V R P ∧ RealizedSpectrum Z D L V P ∧
  (∃ g : ∀ s, Set (P s).Conditions, (∀ s, Generic (P s) (g s)) ∧
    ∀ C : Set (Set.Iic D.rank), (∃ s, spectrum (extension (P s) (g s)) L V D.rank = C) ↔
      Criterion M C) ∧
  ∀ C : Set (Set.Iic D.rank), (∃ s, ∃ G : Set (P s).Conditions, Generic (P s) G ∧
    spectrum (extension (P s) G) L V D.rank = C) ↔ Criterion M C

theorem CommonSpectrum.all {Z : GroundZF M}
    (v : CommonSpectrum Z D L V a b T E I A R H K P)
    (t : GroundData M D L V a b T E J X Y I A R H U K)
    (h : Hyp M D L) : AllSelections Z D L V T R H K P := by
  refine ⟨?_,fun C hc => v.ladders t h C hc.1 hc.2.1 hc.2.2,v.topological h.cf.1⟩
  intro s G gen N C
  have b₀ := (v.2.2.1 s G gen).1
  have eq := b₀.derived h.cf.1
  obtain ⟨_,_,_,_,_,vals,_,cm,cc,_⟩ := b₀
  rw [rank_spectrum h.cf.1] at cm cc
  refine ⟨vals,eq,(rank_points h.cf.1 _).mp ⟨cm,cc⟩,?_⟩
  intro i
  have e : siteSet (atSites D s.val) = s.val := by
    apply every_subset
    rw [rank_code h.cf.1]
    exact s.property.2
  change i ∈ spectrum (extension (P s) G) L V D.rank ↔ _
  rw [eq,← approaches_iff,e]

theorem CommonSpectrum.realizations {Z : GroundZF M}
    (v : CommonSpectrum Z D L V a b T E I A R H K P)
    (o : OrdinalSet D) (ne : ∀ s, Nonempty (P s).Conditions)
    (avail : ∀ s, ∀ p : (P s).Conditions, ∃ G, Generic (P s) G ∧ p ∈ G) :
    Realizations Z D L V R P := by
  have real := v.realized (by
    intro s
    obtain ⟨g,gen,_⟩ := avail s (Classical.choice (ne s))
    exact ⟨g,gen⟩)
  obtain ⟨g,gen⟩ := real.1
  refine ⟨v.dense ne avail,real,⟨g,gen,v.topological o g gen⟩,?_⟩
  intro C
  rw [Criterion,← rank_points o,← real.2.1]
  refine exists_congr fun s => exists_congr fun G => and_congr_right fun _ => ?_
  rw [rank_spectrum o]
  exact ⟨congrArg closedSet,closed_injective⟩

end ClosedSites.Model.Preparation
end
