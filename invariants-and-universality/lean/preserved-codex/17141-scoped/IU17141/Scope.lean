import RootDecoder
import IU17141.Conversion
import Mathlib.Analysis.Asymptotics.Basic

/-! Interface to the public Chapter 17 cardinal valency and to Big O. -/
namespace PlanarHost
universe u v
open Asymptotics Filter
open scoped Cardinal

/-- The finite neighborhood witnesses control precisely the cardinal
valency defined in the public valency lane, including at infinite vertices. -/
theorem bounded_iff_valency {V : Type u} {G : SimpleGraph V} {D : ℕ} :
    Bounded G D ↔ ∀ x, IU.Root.valency G x ≤ D := by
  classical
  unfold IU.Root.valency
  constructor
  · intro h x
    obtain ⟨s, hs, hd⟩ := h x
    have eq : G.neighborSet x = (s : Set V) := Set.ext fun y => (hs y).symm
    rw [eq]
    change Cardinal.mk ↥s ≤ _
    rw [Cardinal.mk_coe_finset]
    exact_mod_cast hd
  · intro h x
    have hfin : Finite (G.neighborSet x) :=
      Cardinal.lt_aleph0_iff_finite.mp ((h x).trans_lt Cardinal.natCast_lt_aleph0)
    let := Fintype.ofFinite (G.neighborSet x)
    refine ⟨(G.neighborSet x).toFinset, fun y => Set.mem_toFinset, ?_⟩
    rw [Set.toFinset_card]
    have hx := h x
    rw [Cardinal.mk_fintype] at hx
    exact_mod_cast hx

/-- Ordinary subgraph embeddings are injective edge-preserving functions. -/
def OrdinaryClass (Δ : ℕ) {W : Type v} (H : SimpleGraph W) : Prop :=
  ∀ {V : Type u} [Countable V] (G : SimpleGraph V), Planar G →
    (∀ x, IU.Root.valency G x ≤ Δ) →
    ∃ f : V ↪ W, ∀ x y, G.Adj x y → H.Adj (f x) (f y)

/-- The induced form spells out both directions of adjacency. -/
def InducedClass (Δ : ℕ) {W : Type v} (H : SimpleGraph W) : Prop :=
  ∀ {V : Type u} [Countable V] (G : SimpleGraph V), Planar G →
    (∀ x, IU.Root.valency G x ≤ Δ) →
    ∃ f : V ↪ W, ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)

theorem InducedClass.ofHost {W : Type v} {H : SimpleGraph W} {Δ : ℕ}
    (h : IsInducedHost.{u,v} H Δ) : InducedClass.{u,v} Δ H := by
  intro V _ G hp hb
  obtain ⟨e⟩ := h G hp (bounded_iff_valency.mpr hb)
  exact ⟨e.toEmbedding, fun _ _ => e.map_adj_iff.symm⟩

theorem OrdinaryClass.toHost {W : Type v} {H : SimpleGraph W} {Δ : ℕ}
    (h : OrdinaryClass.{u,v} Δ H) : IsOrdinaryHost.{u,v} H Δ := by
  intro V _ G hp hb
  exact h G hp (bounded_iff_valency.mp hb)

theorem budget_bigO {Δ a : ℕ} (h : ∀ D, budget D (slots Δ) ≤ 20 * (1+D)^a) :
    (fun D : ℕ => (budget D (slots Δ) : ℝ)) =O[atTop] (fun D => (1 + (D : ℝ))^a) := by
  apply isBigO_of_le' (c := 20)
  intro D
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h D

end PlanarHost
