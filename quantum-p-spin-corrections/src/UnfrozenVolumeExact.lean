module

public import UnfrozenVolumeTransfer
public import OddUnfrozenWitness

@[expose] public section

noncomputable section
open Filter Set Topology MeasureTheory ProbabilityTheory
namespace Paper3.UnfrozenVolume
open Paper3.Cut Paper3.UnfrozenExist

/-- Original strict unfrozen thermal branch: eventual exact fixed-order
volume convergence for both parities, relative to the unchanged Pass 5
physical majority partition. The fixed-n clipped witness and the
n-to-infinity pressure transfer are both proved, not assumptions. -/
theorem strict_unfrozen_volume_exact {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (hstrict : free β Γ < rem β) (hthermal : β < 2*a) :
    ∀ᶠ p in atTop, volumeLimit β Γ p := by
  apply classical_eventual_volume_of_clipping hβ hΓ hstrict hthermal
  intro p r δ hr hδ hg
  let c := δ^2/β^2
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨jumpCost β Γ,c,jumpCost_nn β Γ,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hi := calmClip_integrables (p:=p) (δ:=δ) hn hβ hΓ.le hr
  refine ⟨calmClip n p β Γ r δ,hi.1,hi.2.1,hi.2.2,?_,?_,
    calmClip_second hn hβ hΓ.le hr hδ.le hg⟩
  · intro g
    have h := (calmClip_pos_dom (δ:=δ) hn hβ hΓ.le hr g).2
    rw [calmMass_annealed hβ.le hΓ.le r] at h
    exact h
  · have h := calmClip_first (p:=p) hn hβ hΓ.le hr hδ.le
    have he : -((n:ℝ)*c) = -(n:ℝ)*δ^2/β^2 := by
      dsimp [c]
      ring
    simpa only [he] using h

end Paper3.UnfrozenVolume
#print axioms Paper3.UnfrozenVolume.strict_unfrozen_volume_exact
