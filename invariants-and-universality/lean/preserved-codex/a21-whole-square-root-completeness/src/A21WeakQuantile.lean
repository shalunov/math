import A21WeakTransfer
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

open Set MeasureTheory
noncomputable section
namespace A21Weak

abbrev UnitI := Set.Icc (0 : ℝ) 1

def quantileSet (F : ℝ → ℝ) (u : UnitI) : Set ℝ :=
  Set.Icc 0 1 ∩ F ⁻¹' Set.Ici (u : ℝ)

theorem quantile_nonempty {F : ℝ → ℝ} (h1 : F 1 = 1) (u : UnitI) :
    (quantileSet F u).Nonempty :=
  ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by change (u : ℝ) ≤ F 1; rw [h1]; exact u.2.2⟩⟩

theorem quantile_compact {F : ℝ → ℝ} (hc : Continuous F) (u : UnitI) :
    IsCompact (quantileSet F u) :=
  isCompact_Icc.inter_right (isClosed_Ici.preimage hc)

def quantile (F : ℝ → ℝ) (hc : Continuous F) (h1 : F 1 = 1) (u : UnitI) : UnitI :=
  ⟨sInf (quantileSet F u), ((quantile_compact hc u).sInf_mem (quantile_nonempty h1 u)).1⟩

theorem le_value_quantile {F : ℝ → ℝ} (hc : Continuous F) (h1 : F 1 = 1) (u : UnitI) :
    (u : ℝ) ≤ F (quantile F hc h1 u) :=
  ((quantile_compact hc u).sInf_mem (quantile_nonempty h1 u)).2

theorem quantile_le_iff {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F)
    (h1 : F 1 = 1) (u x : UnitI) :
    quantile F hc h1 u ≤ x ↔ (u : ℝ) ≤ F x := by
  constructor
  · intro h
    exact (le_value_quantile hc h1 u).trans (hm h)
  · intro h
    change sInf (quantileSet F u) ≤ x.1
    exact csInf_le (quantile_compact hc u).bddBelow ⟨x.2,h⟩

theorem monotone_quantile {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F) (h1 : F 1 = 1) :
    Monotone (quantile F hc h1) := by
  intro u v huv
  exact (quantile_le_iff hc hm h1 u _).2 ((show (u : ℝ) ≤ (v : ℝ) from huv).trans (le_value_quantile hc h1 v))

theorem value_quantile {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F)
    (h0 : F 0 = 0) (h1 : F 1 = 1) (u : UnitI) :
    F (quantile F hc h1 u) = u := by
  have hmem : (u : ℝ) ∈ Icc (F 0) (F 1) := by rw [h0,h1]; exact u.2
  obtain ⟨x,hx,hFx⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hmem
  let z : UnitI := ⟨x,hx⟩
  have hq : quantile F hc h1 u ≤ z :=
    (quantile_le_iff hc hm h1 u z).2 (show (u : ℝ) ≤ F x by rw [hFx])
  exact le_antisymm ((hm hq).trans_eq hFx) (le_value_quantile hc h1 u)

end A21Weak

