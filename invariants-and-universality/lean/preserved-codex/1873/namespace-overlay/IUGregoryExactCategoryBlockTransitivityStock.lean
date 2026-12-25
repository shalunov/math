import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.BaireMeasurable
import Lean.Elab.Tactic.Omega

namespace InvariantsUniversality.Chapter4.Interval1873Gregory
open Set Function Filter Topology
open scoped Classical Topology

/-- Transfer residual sets along an open continuous surjection. -/
theorem residual_preimage_of_openQuotientMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [BaireSpace Y] {f : X → Y} (F : IsOpenQuotientMap f)
    {V : Set Y} (hV : V ∈ residual Y) : f ⁻¹' V ∈ residual X := by
  obtain ⟨G,hGV,hG,hgd⟩ := mem_residual.mp hV
  obtain ⟨U,hU,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  apply Filter.mem_of_superset ?_ (Set.preimage_mono hGV)
  rw [Set.preimage_iInter]
  exact countable_iInter_mem.mpr fun n => residual_of_dense_open
    ((hU n).preimage F.continuous) (F.dense_preimage_iff.mpr (hgd.mono (iInter_subset _ _)))

def blockSwapFun (m i : ℕ) : ℕ := if i < m then i+m else if i < m+m then i-m else i

theorem blockSwap_involutive (m : ℕ) : Function.Involutive (blockSwapFun m) := by
  intro i
  by_cases h : i < m
  · have h₁ : ¬ i+m < m := by omega
    have h₂ : i+m < m+m := by omega
    simp only [blockSwapFun,ite_eq_left h,ite_eq_right h₁,ite_eq_left h₂]
    omega
  · by_cases h' : i < m+m
    · have h₁ : i-m < m := by omega
      simp only [blockSwapFun,ite_eq_right h,ite_eq_left h',ite_eq_left h₁]
      omega
    · simp [blockSwapFun,h,h']

def blockSwap (m : ℕ) : ℕ ≃ ℕ :=
  ⟨blockSwapFun m,blockSwapFun m,blockSwap_involutive m,blockSwap_involutive m⟩

/-- The category zero-one test in its literal topological form. -/
theorem residualDichotomy_of_transitive {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (S : Set X) (hS : BaireMeasurableSet S) (A : Set (X ≃ₜ X))
    (hInv : ∀ F ∈ A, ∀ x, F x ∈ S ↔ x ∈ S)
    (hMix : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ F ∈ A, ∃ x ∈ U, F x ∈ V) :
    S ∈ residual X ∨ Sᶜ ∈ residual X := by
  classical
  by_cases hs : S ∈ residual X
  · exact Or.inl hs
  right
  by_contra hn
  obtain ⟨U,hu,heU⟩ := hS.residualEq_isOpen
  obtain ⟨V,hv,heV⟩ := hS.compl.residualEq_isOpen
  have nU : U.Nonempty := nonempty_iff_ne_empty.mpr fun he => hn
    ((heU.mem_iff).mono fun _ h hx => by simpa [he] using h.mp hx)
  have nV : V.Nonempty := nonempty_iff_ne_empty.mpr fun he => hs
    ((heV.mem_iff).mono fun x h => by
      have h' : ¬ x ∉ S := fun hx => by simpa [he] using h.mp hx
      exact not_not.mp h')
  obtain ⟨F,hF,x,hx,hFx⟩ := hMix U V hu hv nU nV
  let W := U ∩ F ⁻¹' V
  have hW : IsOpen W := hu.inter (hv.preimage F.continuous)
  have hNW : W.Nonempty := ⟨x,hx,hFx⟩
  have hW' : ∀ᶠ y : X in residual _, F y ∈ Sᶜ ↔ F y ∈ V :=
    residual_preimage_of_openQuotientMap F.isOpenQuotientMap heV.mem_iff
  obtain ⟨y,hy,hSU,hSV⟩ := (dense_of_mem_residual (heU.mem_iff.and hW')).inter_open_nonempty W hW hNW
  exact (hSV.mpr hy.2) ((hInv F hF y).mpr (hSU.mpr hy.1))

end InvariantsUniversality.Chapter4.Interval1873Gregory

#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.residualDichotomy_of_transitive
#print axioms InvariantsUniversality.Chapter4.Interval1873Gregory.blockSwap_involutive
