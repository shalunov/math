import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Lindelof

open Set TopologicalSpace Metric Filter
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

/-- The choices of a smaller target can be indexed by natural numbers.
The empty open set is available even if the original target is empty. -/
theorem target_refinement {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    {U : Set Y} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Set Y, (∀ n, IsOpen (V n) ∧ closure (V n) ⊆ U ∧
      ∀ y ∈ V n, ∀ z ∈ V n, dist y z < ε) ∧ U ⊆ ⋃ n, V n := by
  let A := {W : Set Y // IsOpen W ∧ closure W ⊆ U ∧ ∀ y ∈ W, ∀ z ∈ W, dist y z < ε}
  let _ : Nonempty A := ⟨⟨∅,isOpen_empty,by rw [closure_empty]; exact empty_subset _,
    fun y hy => (notMem_empty y hy).elim⟩⟩
  have cover : U ⊆ ⋃ W : A, W.val := by
    intro x hx
    have h : U ∩ ball x (ε / 2) ∈ 𝓝 x :=
      inter_mem (hU.mem_nhds hx) (ball_mem_nhds x (half_pos hε))
    obtain ⟨W,⟨hxW,hW⟩,hsub⟩ := (hasBasis_opens_closure x).mem_iff.1 h
    have hsmall : ∀ y ∈ W, ∀ z ∈ W, dist y z < ε := by
      intro y hy z hz
      have hyx := mem_ball.1 (hsub (subset_closure hy)).2
      have hxz := mem_ball'.1 (hsub (subset_closure hz)).2
      exact (dist_triangle y x z).trans_lt ((add_lt_add hyx hxz).trans_eq (add_halves ε))
    exact mem_iUnion.2 ⟨⟨W,hW,hsub.trans inter_subset_left,hsmall⟩,hxW⟩
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    (fun W : A => W.val) (fun W => W.property.1) cover
  exact ⟨fun n => (f n).val,fun n => (f n).property,hf⟩

/-- Mark a nonzero slot coordinate and hold the corresponding base
coordinate constant throughout a single nonempty clopen patch. -/
theorem mark_and_separate {D : Type*} [TopologicalSpace D] [TotallyDisconnectedSpace D]
    [CompactSpace D] [T2Space D] {U : Set D} (hU : IsOpen U) (hNE : U.Nonempty)
    (slot base : D → (ℕ → Bool)) (hs : Continuous slot) (hb : Continuous base)
    (hz : ∀ V : Set D, IsOpen V → V.Nonempty → ∃ d ∈ V, ∃ k, slot d k = true) :
    ∃ C : Set D, IsClopen C ∧ C.Nonempty ∧ C ⊆ U ∧
      ∃ k, (∀ d ∈ C, slot d k = true) ∧
        ∀ d ∈ C, ∀ e ∈ C, base d k ≠ Bool.xor (base e k) (slot e k) := by
  obtain ⟨x,hx,k,hk⟩ := hz U hU hNE
  have hs' : IsOpen {d : D | slot d k = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply k).comp hs)
  have hb' : IsOpen {d : D | base d k = base x k} :=
    (isOpen_discrete ({base x k} : Set Bool)).preimage ((continuous_apply k).comp hb)
  obtain ⟨C,hC,hxC,hsub⟩ :=
    exists_isClopen_mem_of_isOpen (hU.inter (hs'.inter hb')) ⟨hx,hk,rfl⟩
  refine ⟨C,hC,⟨x,hxC⟩,hsub.trans inter_subset_left,k,fun _ h => (hsub h).2.1,?_⟩
  intro d hd e he
  have hd' : base d k = base x k := (hsub hd).2.2
  have he' : base e k = base x k := (hsub he).2.2
  have hsk : slot e k = true := (hsub he).2.1
  rw [hd',he',hsk]
  cases base x k <;> decide

#print axioms target_refinement
#print axioms mark_and_separate

end InvariantsUniversality.LeastSupports.IdealField
