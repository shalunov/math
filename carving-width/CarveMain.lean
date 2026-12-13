module

public import CarveBounds

@[expose] public section

noncomputable section
namespace Carve.Graph
open Finset Carve.Model.Integral

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] (G : Graph V E)

/-- Four pairwise adjacent, pairwise disjoint connected sets: a usual K₄ minor. -/
def Four : Prop :=
  ∃ f : Fin 4 → Finset V, (∀ i, G.Bond (f i)) ∧
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
    (∀ i j, i ≠ j → G.Touch (f i) (f j))

variable [Fintype V] (F : Type*) [Field F]

/-- Width three is equivalent to maximum degree at most three and no tetrahedron minor. -/
theorem forbidden :
    G.Carved 3 univ ↔ G.Subcubic ∧ ¬ G.Four := by
  refine ⟨fun h => ⟨G.carved_subcubic h,?_⟩,?_⟩
  · rintro ⟨_,hb,hd,ht⟩
    obtain ⟨R⟩ := tetra_route hb hd ht
    exact G.no_tetra_route h R
  · rintro ⟨hs,hn⟩
    by_contra hc
    exact hn (G.tetra_minor hs hc)

/-- Sharp comparison, unconditionally. The simple diamond attains the largest
exponent at width at most three. At larger widths, a graph is at least as
hard as the tetrahedron unless it already requires exponent at least four. -/
theorem extremizers :
    Diamond.graph.Simple ∧ Diamond.graph.Carved 3 univ ∧
    K4.graph.Simple ∧ K4.graph.Subcubic ∧ ¬K4.graph.Carved 3 univ ∧
    (G.Carved 3 univ → G.tau F ≤ Diamond.graph.tau F) ∧
    (G.Subcubic → ¬ G.Carved 3 univ → K4.graph.tau F ≤ G.tau F) ∧
    (¬ G.Subcubic → 4 ≤ G.tau F) := by
  refine ⟨Diamond.simple, Diamond.carved, K4.simple, by unfold Subcubic; decide,
    ?_, (G.extremal F).1, (G.extremal F).2.2, ?_⟩
  · intro h
    apply K4.graph.no_tetra_route h
    exact {
      pole := Function.Embedding.refl _
      label := some
      reach := fun _ i hi => ⟨i,hi,rfl⟩
      connected := by
        intro i x y hx hy
        exact (show x = y from Option.some.inj (hx.trans hy.symm)) ▸ .refl }
  · intro h
    unfold Subcubic at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    have h4 : 4 ≤ (G.rim {v}).card := by omega
    exact le_trans (by exact_mod_cast h4) (G.degree_le_tau F v)

/-- Matrix-exponent version, with no assumption on either rectangular exponent.
At width at most three, a simple noncactus attains the maximum. Cacti are cubic
or easier. Every graph outside width three satisfies the stated lower bound. -/
theorem rectangular :
    Diamond.graph.tau F = max 3 (exponent F 2 1 1) ∧
    (G.Carved 3 univ → G.tau F ≤ max 3 (exponent F 2 1 1)) ∧
    (¬G.Carved 3 univ → min 4 (exponent F 3 3 3 / 2) ≤ G.tau F) ∧
    (G.Simple → G.Carved 3 univ →
      (G.Three → G.tau F = max 3 (exponent F 2 1 1)) ∧ (¬G.Three → G.tau F ≤ 3)) := by
  refine ⟨diamond_formula F, (G.gap_unconditional F).1, (G.gap_unconditional F).2,
    fun hs hc => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨R⟩ := (G.three_iff_theta hs).mp h
    exact (diamond_equal F hc R).trans (diamond_formula F)
  · intro h
    have hh := G.theta_or_safe hs (G.carved_subcubic hc)
    exact G.tau_of_safe F (hh.resolve_left (fun r => h ((G.three_iff_theta hs).mpr r)))

/-- Numerical specialization. The two hypotheses here are precisely the
instances (2,1,1) and (3,3,3) of the rectangular matrix-exponent theorem.
They are explicit because this development uses only Mathlib. -/
theorem numerical_from_estimates (rect : exponent F 2 1 1 = 25/8) (sq : exponent F 3 3 3 = 27/4) :
    (G.tau F ≤ 25/8 ↔ G.Carved 3 univ) ∧
    (G.tau F < 27/8 ↔ G.Carved 3 univ) ∧
    Diamond.graph.tau F = 25/8 ∧
    (G.Simple → (G.tau F = 25/8 ↔ G.Carved 3 univ ∧ G.Three)) := by
  obtain ⟨a,b,c⟩ := G.gap_two F rect sq
  refine ⟨a,b,c,fun hs => ⟨?_,?_⟩⟩
  · intro h
    have hc := a.mp h.le
    refine ⟨hc,?_⟩
    by_contra hn
    have := ((G.rectangular F).2.2.2 hs hc).2 hn
    linarith
  · rintro ⟨hc,ht⟩
    obtain ⟨R⟩ := (G.three_iff_theta hs).mp ht
    exact (diamond_equal F hc R).trans c

end Carve.Graph
end

