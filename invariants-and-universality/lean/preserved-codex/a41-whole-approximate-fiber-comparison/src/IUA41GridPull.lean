import IUA41Pull
import IUA41Grid
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace IUA41

variable {Z D : Type} [MeasurableSpace Z]

namespace Grid

variable (G : Grid Z D) (μ : Measure Z)

abbrev Hilb := Lp ℝ 2 (G.law μ)

/-- Pullbacks on the incidence space, with an irrelevant default away
from the class of admissible transformations. -/
def shift (R : Z → Z) : G.Hilb μ →ₗᵢ[ℝ] G.Hilb μ :=
  if h : G.OK μ R then Lp.compMeasurePreservingₗᵢ ℝ _ h.preserve_lift
  else LinearIsometry.id

variable {G μ} {R S : Z → Z}

theorem OK.shift_ae (h : G.OK μ R) (f : G.Hilb μ) :
    ⇑(G.shift μ R f) =ᵐ[G.law μ] ⇑f ∘ h.lift := by
  rw [shift, dite_eq_left h]
  exact Lp.coeFn_compMeasurePreserving f h.preserve_lift

theorem OK.match_lift (h : G.OK μ R) {w : Z × ℕ} (hw : G.valid w.1 w.2)
    {j : ℕ} (hj : G.valid (R w.1) j) (e : G.name w.1 w.2 = G.name (R w.1) j) :
    h.lift w = (R w.1, j) :=
  Prod.ext rfl (G.unique (R w.1) _ _ (h.spec hw).1 hj ((h.spec hw).2.symm.trans e))

theorem OK.shift_comp (r : G.OK μ R) (s : G.OK μ S) (f : G.Hilb μ) :
    G.shift μ R (G.shift μ S f) = G.shift μ (S ∘ R) f := by
  apply Lp.ext
  refine (r.shift_ae _).trans ((EventuallyEq.comp_tendsto (s.shift_ae _)
    r.preserve_lift.quasiMeasurePreserving.tendsto_ae).trans ?_)
  refine EventuallyEq.trans ?_ ((s.comp r).shift_ae _).symm
  filter_upwards [G.active_ae μ] with w hw
  have hs := s.spec (r.spec hw).1
  exact congrArg f ((s.comp r).match_lift hw hs.1 ((r.spec hw).2.trans hs.2)).symm

def pull (G : Grid Z D) (μ : Measure Z) : Pull Z (G.Hilb μ) where
  ok := G.OK μ
  op := G.shift μ
  closed hr hs := OK.comp hs hr
  comp hr hs := OK.shift_comp hr hs
  ident f := by
    apply Lp.ext
    refine ((G.idOK μ).shift_ae f).trans ?_
    filter_upwards [G.active_ae μ] with w hw
    exact congrArg f ((G.idOK μ).match_lift hw hw rfl)

/-- Invariant vectors have the same values at all matching active
indices simultaneously, almost everywhere in the base. -/
theorem transport {f : G.Hilb μ} (h : (G.pull μ).locks f R) :
    ∀ᵐ z ∂μ, ∀ i, G.valid z i → ∀ j, G.valid (R z) j →
      G.name z i = G.name (R z) j → f (z,i) = f (R z,j) := by
  have hr : G.OK μ R := h.1
  have e : G.shift μ R f = f := h.2
  have H := hr.shift_ae f
  rw [e] at H
  filter_upwards [G.slice_ae H] with z hz
  intro i hi j hj eq
  exact (hz i hi).trans (congrArg f (hr.match_lift (w := (z,i)) hi hj eq))

end Grid
end IUA41
