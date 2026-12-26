import Family
import Ideal
import Mathlib.Order.Antisymmetrization

/-!
# Corollary A.3.1 (new:app:cofinite)

An independent proof using disjoint unions of paths. The order is the
antisymmetrization of the minor preorder on countable graphs.
-/

open SimpleGraph

namespace CofiniteChain

def MinorTwins {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Minor G H ∧ Minor H G

structure CountableGraph where
  Vertex : Type
  graph : SimpleGraph Vertex
  countable : Countable Vertex

instance : Preorder CountableGraph where
  le G H := Minor G.graph H.graph
  le_refl G := Minor.refl G.graph
  le_trans _ _ _ := Minor.trans

abbrev MinorOrder := Antisymmetrization CountableGraph (· ≤ ·)

def twinClass (G : CountableGraph) : MinorOrder :=
  toAntisymmetrization (· ≤ ·) G

theorem twinClass_eq_iff (G H : CountableGraph) :
    twinClass G = twinClass H ↔ MinorTwins G.graph H.graph :=
  toAntisymmetrization_eq (· ≤ ·) G H

theorem twinClass_lt_iff (G H : CountableGraph) :
    twinClass G < twinClass H ↔ Minor G.graph H.graph ∧ ¬ Minor H.graph G.graph :=
  toAntisymmetrization_lt_toAntisymmetrization_iff.trans lt_iff_le_not_ge

def chain (n : ℕ) : CountableGraph := ⟨_, U n, inferInstance⟩

theorem chain_strict : StrictMono (fun n => twinClass (chain n)) := by
  intro m n h
  exact (twinClass_lt_iff _ _).mpr
    ⟨U_minor_iff.mpr h.le, fun k => h.not_ge (U_minor_iff.mp k)⟩

theorem chain_not_twins {m n : ℕ} (h : m ≠ n) : ¬ MinorTwins (U m) (U n) :=
  fun t => h (le_antisymm (U_minor_iff.mp t.1) (U_minor_iff.mp t.2))

/-- An infinite strictly increasing chain modulo minor twins, with
infinite countable co-finite representatives of maximum degree at most three. -/
theorem corollary_A_3_1.{v} :
    ∃ C : ℕ → CountableGraph,
      (∀ n, IsCofinite.{0,v} (C n).graph ∧ DegreeAtMost (C n).graph 3) ∧
      StrictMono (fun n => twinClass (C n)) := by
  refine ⟨chain, fun n => ⟨cofinite_U n, ?_⟩, chain_strict⟩
  obtain ⟨lf, hl⟩ := degree_U n
  exact ⟨lf, fun x => (hl x).trans (by decide)⟩

/-- The same conclusion with the quantified ideal and degree test spelled out. -/
theorem corollary_A_3_1_explicit.{v} :
    ∃ C : ℕ → CountableGraph,
      (∀ n, (Infinite (C n).Vertex ∧ Countable (C n).Vertex ∧
        ∃ L : List (Σ k : ℕ, SimpleGraph (Fin k)),
          ∀ {W : Type v} [Countable W] (H : SimpleGraph W),
            Minor H (C n).graph ↔ ∀ F ∈ L, ¬ Minor F.2 H) ∧
        (∃ h : (C n).graph.LocallyFinite,
          ∀ x, @SimpleGraph.degree _ (C n).graph x (h x) ≤ 3)) ∧
      StrictMono (fun n => toAntisymmetrization (· ≤ ·) (C n)) :=
  corollary_A_3_1.{v}

end CofiniteChain
