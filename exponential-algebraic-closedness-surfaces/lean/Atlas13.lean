module
public import Enumeration13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo

def OnBox (n r : ℕ) (A : Set (Set (Space n))) :=
  ∃ K B : ℕ, ∀ X ∈ A, ∃ g : Fin K → Space 1 → Space n,
    (∀ i j, JetBound r B (fun t => g i t j)) ∧
    ∀ x ∈ X, ∃ i t, cube t ∧ g i t = x

/-- The prefactor in the first derivative bound before taking powers is 2n+1.
    The final jet bound depends only on n and r, even across formats. -/
theorem uniform_jets (n : ℕ) (hr : 0 < r) :
    ∃ C : ℕ, ∀ {b : Bool}, Scalar b →
      ∀ A : Set (Set (Space n)), Family b A → (∀ X ∈ A, DimLE 1 X) →
      (∀ X ∈ A, ∀ x ∈ X, inBox x) →
      ∃ K : ℕ, ∀ X ∈ A, ∃ g : Fin K → Space 1 → Space n,
        (∀ i j, JetBound r C (fun t => g i t j)) ∧
        ∀ x ∈ X, ∃ i t, cube t ∧ g i t = x := by
  obtain ⟨C,hC⟩ := profile_jet hr (speed n)
  refine ⟨C,?_⟩
  rintro b u A ⟨I,inst,F,hf,ha⟩ hd hb
  obtain ⟨K,hK⟩ := family_pack u (F := F) hf r
  refine ⟨K,fun X hx => ?_⟩
  obtain ⟨z,rfl⟩ := ha X hx
  obtain ⟨D,hD⟩ := hK z (hd _ hx) (hb _ hx)
  refine ⟨fun i t j => (D i).val j 0 ((t 0)^r),fun i j => hC _ ((D i).property j),?_⟩
  intro x h
  obtain ⟨i,t,ht,he⟩ := hD x h
  obtain ⟨v,hv,rfl⟩ := power_onto hr ht
  exact ⟨i,fun _ => v,fun _ => hv,funext he⟩

theorem semialgebraic (hr : 0 < r) {A : Set (Set (Space n))}
    (h : Family false A) (hd : ∀ X ∈ A, DimLE 1 X)
    (hb : ∀ X ∈ A, ∀ x ∈ X, inBox x) : OnBox n r A := by
  obtain ⟨C,hC⟩ := uniform_jets n hr
  obtain ⟨K,hK⟩ := hC scalar_false _ h hd hb
  exact ⟨K,C,hK⟩

theorem unit_of_unary (u : Local.Unary) (hr : 0 < r) : UnitCharts n 1 r := by
  intro A h hd hb
  obtain ⟨C,hC⟩ := uniform_jets n hr
  obtain ⟨K,hK⟩ := hC (of_unary u) _ h hd hb
  exact ⟨K,C,hK⟩

theorem curve_equivalence (hn : 2 ≤ n) (w : ℕ) :
    Local.Parametrizes n w 1 ↔ Local.Unary :=
  ⟨Local.unary_of_one hn,fun h => scale_charts (unit_of_unary h (by unfold order;omega))⟩

end EAC.ResultI.Count.HP.Uniform
end
