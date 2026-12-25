import BHSpan
import Mathlib.LinearAlgebra.LinearPMap

/-!
A local description consists of a relation subspace and its prescribed
linear central values. Its graph is specified by at most μ pairs even
if the field is larger than μ.
-/
namespace Blocks
open Cardinal
universe u
variable {k A D J : Type u} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup D] [Module k D] {μ δ : Cardinal.{u}}

theorem graph_description (hr : Module.rank k A ≤ μ) (f : A →ₗ.[k] D) :
    ∃ w : μ.ord.ToType → A × D, Submodule.span k (Set.range w) = f.graph := by
  let c := Module.Free.chooseBasis k f.domain
  have hc := c.mk_eq_rank''.trans_le (f.domain.rank_le.trans hr)
  obtain ⟨e⟩ := (le_def _ _).mp (hc.trans_eq (mk_ord_toType μ).symm)
  let u := f.domain.subtype.prod f.toFun
  let w := Function.extend e (u ∘ c) (fun _ => 0)
  refine ⟨w,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      unfold w
      rw [e.injective.extend_apply]
      exact f.mem_graph (c j)
    · unfold w
      rw [Function.extend_apply' _ _ _ h]
      exact f.graph.zero_mem
  · intro x hx
    obtain ⟨y,rfl⟩ := (f.mem_graph_iff').mp hx
    have hy : y ∈ Submodule.span k (Set.range c) := by rw [c.span_eq]; trivial
    change u y ∈ _
    refine Submodule.span_induction (p := fun z _ => u z ∈ Submodule.span k (Set.range w))
      ?_ (by simp) ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨e j,e.injective.extend_apply _ _ j⟩
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ _ ha

theorem descriptions (hμ : ℵ₀ ≤ μ) (hd : μ ≤ δ) (ha : #A ≤ 2^δ) (hD : #D ≤ 2^δ)
    (hr : Module.rank k A ≤ μ) : #(A →ₗ.[k] D) ≤ 2^δ := by
  choose w hw using graph_description (D := D) hr
  have h : Function.Injective w := by
    intro f g eq
    exact LinearPMap.eq_of_eq_graph (by rw [← hw, ← hw g, eq])
  apply (mk_le_of_injective h).trans
  rw [mk_arrow,lift_id,lift_id,mk_ord_toType]
  have hδ := hμ.trans hd
  calc
    #(A × D) ^ μ ≤ (2^δ) ^ μ :=
      power_le_power_right (Table.pair_card (hδ.trans (cantor δ).le) ha hD)
    _ ≤ (2^δ) ^ δ := power_le_power_left (aleph0_pos.trans_le
        (hδ.trans (cantor δ).le)).ne' hd
    _ = 2^δ := by rw [← power_mul, mul_eq_self hδ]

theorem local_descriptions {m : A →ₗ[k] A →ₗ[k] A} {lie : Bool} {n : ℕ} {g : J → A}
    (law : Width.Law lie m) (nil : ∀ v, word m (n+1) v = 0) (gen : Width.AlgGenerates m g)
    (hμ : ℵ₀ ≤ μ) (hd : μ ≤ δ) (hk : #k ≤ 2^δ) (hD : #D ≤ 2^δ) (hj : #J ≤ μ) :
    #(A →ₗ.[k] D) ≤ 2^δ := by
  have h := hd.trans (cantor δ).le
  exact descriptions hμ hd (gen_card gen (hμ.trans h) hk (hj.trans h)) hD
    (local_rank law nil gen hμ hj)

end Blocks
