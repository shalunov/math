import IUCompactFibreSeparation

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

universe u

theorem prefixCenter_wordRead_below (y : Cantor) {n m : ℕ} (h : n≤m) :
    wordRead n (BitRealizer.prefixCenter m (wordRead m y))=wordRead n y := by
  funext i
  have hi : i.val<m := i.isLt.trans_le h
  simp [wordRead,BitRealizer.prefixCenter,hi]

theorem ClopenLayerField.clopen_hit_iff {X : Type u} [MeasurableSpace X] (D : ClopenLayerField X)
    (t : CubeCellName) (x : X) :
    (fibreSection D.graph x∩cubeCell t).Nonempty ↔
      ∀ n : ℕ,∃ w : PrimeWord (max n t.1),
        BitRealizer.prefixCenter (max n t.1) w∈cubeCell t ∧
        ∀ k≤n,x∈D.accepted k (wordRead k (BitRealizer.prefixCenter (max n t.1) w)) := by
  constructor
  · rintro ⟨y,hy,ht⟩ n
    refine ⟨wordRead (max n t.1) y,?_,fun k hk=>?_⟩
    · change wordRead t.1 (BitRealizer.prefixCenter (max n t.1) (wordRead (max n t.1) y))=t.2
      rw [prefixCenter_wordRead_below y (le_max_right _ _)]
      exact ht
    · rw [prefixCenter_wordRead_below y (hk.trans (le_max_left _ _))]
      exact hy k
  · intro h
    let C (n : ℕ) :=
      cubeCell t ∩ ⋂ (k : ℕ) (_ : k≤n),wordRead k ⁻¹' {w : PrimeWord k | x∈D.accepted k w}
    have cl (n : ℕ) : IsClosed (C n) :=
      (cubeCell_closed t).inter (isClosed_iInter (fun k=>isClosed_iInter (fun _=>
        (isClosed_discrete _).preimage (continuous_wordRead k))))
    have nest (n : ℕ) : C (n+1) ⊆ C n := by
      intro y hy
      exact ⟨hy.1,mem_iInter.mpr (fun k=>mem_iInter.mpr (fun hk=>
        mem_iInter.mp (mem_iInter.mp hy.2 k) (hk.trans (Nat.le_succ _))))⟩
    have existsC (n : ℕ) : (C n).Nonempty := by
      obtain ⟨w,hw,h'⟩ := h n
      exact ⟨BitRealizer.prefixCenter (max n t.1) w,hw,mem_iInter.mpr (fun k=>mem_iInter.mpr (h' k))⟩
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C nest existsC
      (cl 0).isCompact cl
    refine ⟨y,?_ ,(mem_iInter.mp hy 0).1⟩
    intro k
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hy k).2 k) le_rfl

theorem ClopenLayerField.clopen_hit_borel {X : Type u} [MeasurableSpace X]
    (D : ClopenLayerField X) (t : CubeCellName) :
    MeasurableSet {x | (fibreSection D.graph x ∩ cubeCell t).Nonempty} := by
  have eq : {x | (fibreSection D.graph x∩cubeCell t).Nonempty} =
      {x | ∀ n : ℕ,∃ w : PrimeWord (max n t.1),
        BitRealizer.prefixCenter (max n t.1) w∈cubeCell t ∧
        ∀ k≤n,x∈D.accepted k (wordRead k (BitRealizer.prefixCenter (max n t.1) w))} :=
    Set.ext (D.clopen_hit_iff t)
  rw [eq]
  exact (Measurable.forall (fun n=>Measurable.exists (fun w=>measurable_const.and
    (Measurable.forall (fun k=>(measurable_const (a:=k≤n)).imp
      (measurableSet_setOfPred.mp (D.borel k (wordRead k (BitRealizer.prefixCenter (max n t.1) w))))))))).setOf

/-- Borel clopen hits of an actual Borel compact-section field, with no
extra measurable exhaustion or field-coding hypothesis. -/
theorem compact_graph_clopen_hit_borel {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {P : Set (X×Cantor)} (mP : MeasurableSet P)
    (comp : ∀ x,IsCompact (fibreSection P x)) (t : CubeCellName) :
    MeasurableSet {x | (fibreSection P x ∩ cubeCell t).Nonempty} := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  have dis (x : X) : Disjoint (closure (fibreSection P x)) (fibreSection Pᶜ x) := by
    rw [(comp x).isClosed.closure_eq]
    exact disjoint_compl_right
  obtain ⟨D,inc,avoid⟩ := compact_fibre_separation mP.analyticSet mP.compl.analyticSet dis
  have eq : P=D.graph := inc.antisymm (disjoint_compl_left_iff_subset.mp avoid)
  rw [eq]
  exact D.clopen_hit_borel t

end InvariantsUniversality.CountableNovikov
