module
public import OrbitOpenGraphCliqueExact
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
open Set Function Metric MeasureTheory
open scoped Topology Classical
universe u v
namespace IU.CompactDynamics
noncomputable section

variable {K : Type u} [MetricSpace K] [CompactSpace K] [Nonempty K]

omit [Nonempty K] in
theorem colored_profiles_separable {P : Type v} (f : P → C(K,K))
    (h : ∀ ε > (0 : ℝ), ColorSmall (fun x y => ε < orbitDelta (f x) (f y)) Set.univ) :
    OrbitSeparable (Set.range f) := by
  choose c hc using fun n => h (orbitScale n) (orbitScale_pos n)
  let d (n : ℕ) (i : Set.range (c n)) := f i.property.choose
  let D := ⋃ n : ℕ, Set.range (d n)
  refine ⟨D,Set.countable_iUnion (fun n => Set.countable_range (d n)),?_,?_⟩
  · intro T hT
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hT
    obtain ⟨b,rfl⟩ := hm
    exact Set.mem_range_self b.property.choose
  · rintro _ ⟨x,rfl⟩ ε hε
    obtain ⟨n,hn⟩ := (tendsto_orbitScale.eventually (gt_mem_nhds hε)).exists
    let j : Set.range (c n) := ⟨c n x,Set.mem_range_self x⟩
    refine ⟨d n j,Set.mem_iUnion.mpr ⟨n,Set.mem_range_self j⟩,?_⟩
    have hle : orbitDelta (d n j) (f x) ≤ orbitScale n := by
      apply le_of_not_gt
      intro jx
      exact (hc n j.property.choose trivial x trivial jx) j.property.choose_spec
    exact hle.trans_lt hn

def SeparatedCantorFamily (F : Set C(K,K)) : Prop :=
  ∃ (ε : ℝ) (f : CantorAlphabet → C(K,K)), 0 < ε ∧ Topology.IsEmbedding f ∧
    Set.range f ⊆ F ∧ ∀ a b, a ≠ b → ε < orbitDelta (f a) (f b)

theorem analytic_nonseparable_separated_cantor (F : Set C(K,K))
    (hA : AnalyticSet F) (hn : ¬OrbitSeparable F) : SeparatedCantorFamily F := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f,hf,rfl⟩
  · exact (hn ⟨∅,Set.countable_empty,Set.empty_subset _,by simp⟩).elim
  have hE : ∃ ε : ℝ, 0 < ε ∧ ¬ColorSmall (fun x y => ε < orbitDelta (f x) (f y)) Set.univ := by
    by_contra! h
    exact hn (colored_profiles_separable f h)
  obtain ⟨ε,hε,hE⟩ := hE
  let _ : MetricSpace (ℕ → ℕ) := PiNat.metricSpaceNatNat
  have hO : IsOpen {p : (ℕ → ℕ) × (ℕ → ℕ) | ε < orbitDelta (f p.1) (f p.2)} :=
    (orbitDelta_superlevel_open ε).preimage ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
  obtain ⟨g,hg,hg'⟩ := nonColorSmall_open_graph_cantor _ hO
    (fun {x y} h => (orbitDelta_comm (f x) (f y)) ▸ h) hE
  have hi : Function.Injective (f ∘ g) := by
    intro a b hab
    by_contra hne
    have hh := hg' a b hne
    change f (g a) = f (g b) at hab
    rw [hab,(orbitDelta_eq_zero_iff (f (g b)) (f (g b))).mpr rfl] at hh
    exact hε.not_gt hh
  exact ⟨ε,f ∘ g,hε,((hf.comp hg).isClosedEmbedding hi).isEmbedding,
    Set.range_comp_subset_range _ _,hg'⟩

#print axioms analytic_nonseparable_separated_cantor
end
end IU.CompactDynamics
