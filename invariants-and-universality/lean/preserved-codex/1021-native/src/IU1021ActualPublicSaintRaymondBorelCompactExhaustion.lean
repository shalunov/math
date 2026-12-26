import IUOrdinaryBorelCompactDecomposition
import IU1021VietorisMeasurableOfClosedHits

open MeasureTheory Set Topology TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.CountableNovikov

noncomputable section

variable {X Y : Type*}
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Preserve the same graph and same compact fibres in a closed hit
test, then use the published actual compact graph projection. -/
theorem measurable_originalCompactFibre_closed_hit_1021
    (D : Set (X × Y)) (hD : MeasurableSet D)
    (hComp : ∀ x, IsCompact (Prod.mk x ⁻¹' D))
    (Q : Set Y) (hQ : IsClosed Q) :
    MeasurableSet {x | ((Prod.mk x ⁻¹' D) ∩ Q).Nonempty} := by
  let C := D ∩ (Prod.snd ⁻¹' Q)
  have hCm : MeasurableSet C := hD.inter (measurable_snd hQ.measurableSet)
  have hCc (x : X) : IsCompact (Prod.mk x ⁻¹' C) :=
    (hComp x).inter_right hQ
  have he : {x | ((Prod.mk x ⁻¹' D) ∩ Q).Nonempty} = Prod.fst '' C := by
    ext x
    constructor
    · rintro ⟨y,hy,hyQ⟩
      exact ⟨(x,y),⟨hy,hyQ⟩,rfl⟩
    · rintro ⟨⟨x',y⟩,h,rfl⟩
      exact ⟨y,h.1,h.2⟩
  rw [he]
  exact compact_graph_projection_borel hCm hCc

/-- Full original ordinary Borel compact exhaustion at the supplied
Borel Kσ graph. This directly consumes the published arbitrary-domain
Saint-Raymond decomposition, not an assumed rectangle cover. Empty
fibres stay empty compacta; all equalities are pointwise. -/
theorem ordinary_borel_monotoneCompactExhaustion_1021
    (P : Set (X × Y)) (hP : MeasurableSet P)
    (hSigma : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P)) :
    ∃ K : ℕ → X → Compacts Y,
      (∀ n, @Measurable X (Compacts Y) _ (borel _) (K n)) ∧
      (∀ x, Monotone (fun n => (K n x : Set Y))) ∧
      ∀ x, Prod.mk x ⁻¹' P = ⋃ n, (K n x : Set Y) := by
  obtain ⟨D,hDm,hDc,hCover⟩ := ordinary_borel_compact_decomposition hP hSigma
  let E (n : ℕ) := ⋃ i : Fin (n+1), D i.val
  have hEm (n : ℕ) : MeasurableSet (E n) := MeasurableSet.iUnion fun i => hDm i.val
  have hEc (n : ℕ) (x : X) : IsCompact (Prod.mk x ⁻¹' E n) := by
    change IsCompact (Prod.mk x ⁻¹' (⋃ i : Fin (n+1), D i.val))
    rw [preimage_iUnion]
    exact isCompact_iUnion (fun i : Fin (n+1) => hDc i.val x)
  let K (n : ℕ) (x : X) : Compacts Y := ⟨Prod.mk x ⁻¹' E n,hEc n x⟩
  refine ⟨K,?_ ,?_ ,?_⟩
  · intro n
    apply measurable_vietoris_of_closed_hits_1021
    intro Q hQ
    exact measurable_originalCompactFibre_closed_hit_1021 (E n) (hEm n) (hEc n) Q hQ
  · intro x n m hnm y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt (Nat.succ_le_succ hnm)⟩,hi⟩
  · intro x
    ext y
    constructor
    · intro hy
      change (x,y) ∈ P at hy
      rw [← hCover] at hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_self n⟩,hn⟩⟩
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hn
      change (x,y) ∈ P
      rw [← hCover]
      exact mem_iUnion.mpr ⟨i.val,hi⟩

end

end InvariantsUniversality.InvariantChoice.Concentration1021
