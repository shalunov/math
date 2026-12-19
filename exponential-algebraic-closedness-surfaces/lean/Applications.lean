module
public import Plane
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {n k : ℕ} {V : Set (Point n)}

theorem curve_model (hv : Hyp V) (hf : Fold V) (hc : AddDim V 1) : Modeled V :=
  by_contra fun h => no_uniformization hv hf hc h (uniformize_of_plane plane_model)

/-- The unrestricted existence conclusion for additive dimension at most one,
without a fold or normalization assumption. -/
theorem curve_hit (hn : 0 < n) (hv : Hyp V) (h : ¬AtLeast V Prod.fst 2) : Hit V := by
  have hd : AddDim V 1 := ⟨positive_dimension hn hv,h⟩
  obtain ⟨W,hw,hW,hf⟩ := slice_proof n hn V hv (branch_small (.curve hd))
  have hc : AddDim W 1 := by
    refine ⟨positive_dimension hn hW,?_⟩
    rintro ⟨u,hu⟩
    exact h ⟨u,fun f hp hz => hu f hp fun p ha => hz p (hw ha)⟩
  obtain ⟨x,hx⟩ := (curve_model hW hf hc).hit
  exact ⟨x,hw hx⟩

/-- A tight base of additive dimension one always has a graph point. -/
theorem tight_base (hv : Hyp V) {A : Rows k n} (ht : Tight V A)
    (hc : AddDim (imageClosure V A) 1) : Hit (imageClosure V A) :=
  curve_hit ht.1 (tight_projection hv ht).1 hc.2

theorem remaining (h : ¬Target) :
    ∃ n, 0 < n ∧ ∃ V : Set (Point n), Hyp V ∧ Fold V ∧
      ∃ R, Request V R ∧ ¬Served V R ∧ ∃ f, Principal V R f ∧ Outstanding V R f :=
  (resultI_obstruction h).resolve_left (not_not.mpr plane_model)
end EAC.ResultI
end
