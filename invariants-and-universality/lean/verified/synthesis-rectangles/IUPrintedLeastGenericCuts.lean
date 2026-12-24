import IUIndependentPairTests

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Filter Topology
open scoped Classical
noncomputable section

def PrintedGenericCut {a : Ordinal.{u}} (D : DiagramSpec a)
    (E : Diagram D → Diagram D → Prop) (j : Ordinal.{u}) : Prop :=
  ∃ C : Set (Diagram D), C ∈ residual _ ∧
    ∀ x ∈ C, ∀ y ∈ C, Prefix D j x y → E x y

theorem printedGenericCut_exists_least {a : Ordinal.{u}} (D : DiagramSpec a)
    (E : Diagram D → Diagram D → Prop)
    (he : ∀ {x y}, Prefix D a x y → E x y) :
    ∃ j ≤ a, PrintedGenericCut D E j ∧ ∀ k<j, ¬ PrintedGenericCut D E k := by
  let C := {j : Ordinal.{u} | j ≤ a ∧ PrintedGenericCut D E j}
  have hn : C.Nonempty := ⟨a,le_rfl,univ,Filter.univ_mem,fun x _ y _ h => he h⟩
  obtain ⟨j,hj,hle⟩ := (wellFounded_lt (α:=Ordinal.{u})).has_min C hn
  refine ⟨j,hj.1,hj.2,fun k hk h => ?_⟩
  exact hle k ⟨hk.le.trans hj.1,h⟩ hk

/-- Countably many least generic cuts use one Borel comeager set of
INDIVIDUAL diagrams. No statement about an anonymous comeager subset
of the pair product is substituted for this step. -/
theorem printedGenericCut_commonIndividualDomain {a : Ordinal.{u}}
    (D : DiagramSpec a) [Countable (Rank a)] {I : Type v} [Countable I]
    (E : I → Diagram D → Diagram D → Prop) (j : I → Ordinal.{u})
    (hj : ∀ i, PrintedGenericCut D (E i) (j i)) :
    ∃ G : Set (Diagram D), G ∈ residual _ ∧ IsGδ G ∧ G ⊆ printedGenericDiagrams D ∧
      ∀ i x, x ∈ G → ∀ y, y∈G → Prefix D (j i) x y → E i x y := by
  have : PolishSpace (Diagram D) := diagramPolish D
  choose C hC himp using hj
  have hAll : ∀ᶠ x : Diagram D in residual _, ∀ i, x∈C i :=
    eventually_countable_forall.mpr (fun i => hC i)
  have hG : ∀ᶠ x : Diagram D in residual _, x∈printedGenericDiagrams D :=
    genericDistinctEntries id D.shape
  obtain ⟨G,hSub,hGdelta,hDense⟩ := mem_residual.mp (hG.and hAll)
  exact ⟨G,mem_residual.mpr ⟨G,Subset.rfl,hGdelta,hDense⟩,hGdelta,fun _ hx => (hSub hx).1,
    fun i x hx y hy => himp i x ((hSub hx).2 i) y ((hSub hy).2 i)⟩

theorem printedGenericCut_independentBelow {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a) (j : Ordinal.{u}) (k : Rank a)
    (hk : k.1<j)
    (E : Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) → Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y → E x y)
    (hLeast : ∀ t<j, ¬ PrintedGenericCut (printedDiagramSpec S) E t)
    (hB : ∀ (X : Type (u+1)) [TopologicalSpace X] [PolishSpace X]
      (l r : X → Diagram (printedDiagramSpec S)), Continuous l → Continuous r →
        BaireMeasurableSet {x | E (l x) (r x)}) :
    {q : IndependentPairData (printedDiagramSpec S) k.1 | ¬ E q.left q.right} ∈ residual _ := by
  have : Countable (Rank a) := hc
  have : PolishSpace (RawPrefix (printedDiagramSpec S) k.1) := rawPrefixPolish _ _
  have : PolishSpace (RawSuffix (printedDiagramSpec S) k.1) := rawSuffixPolish _ _
  exact independentGenericDisagreement_baire hc S k.1 E hE hExt (hLeast _ hk)
    (hB _ _ _ (IndependentPairData.left_continuous _ _) (IndependentPairData.right_continuous _ _))

/-- Put the original Baire target and all least-cut implications
on one genuine common domain of individual diagrams. -/
theorem printedGenericCut_openPatch {a : Ordinal.{u}} (D : DiagramSpec a) [Countable (Rank a)]
    {I : Type v} [Countable I] (E : I → Diagram D → Diagram D → Prop) (j : I → Ordinal.{u})
    (hj : ∀ i, PrintedGenericCut D (E i) (j i))
    (V : Set (Diagram D)) (hV : BaireMeasurableSet V) (hv : Vᶜ ∉ residual _) :
    ∃ O : Set (Diagram D), O.Nonempty ∧ IsOpen O ∧
    ∃ G : Set (Diagram D), G ∈ residual _ ∧ IsGδ G ∧ O ∩ G ⊆ V ∩ printedGenericDiagrams D ∧
      ∀ i x, x∈G → ∀ y, y∈G → Prefix D (j i) x y → E i x y := by
  have : PolishSpace (Diagram D) := diagramPolish D
  obtain ⟨U,hu,he⟩ := hV.residualEq_isOpen
  have huh : U.Nonempty := by
    by_contra hn
    apply hv
    rw [not_nonempty_iff_eq_empty.mp hn] at he
    exact he.mem_iff.mono (fun x hx => fun hp => hx.mp hp)
  obtain ⟨C,hC,_,hSub,himp⟩ := printedGenericCut_commonIndividualDomain D E j hj
  have hC' : ∀ᶠ x in residual (Diagram D), x∈C := hC
  have hD : ∀ᶠ x in residual (Diagram D), x∈C ∧ (x∈V ↔ x∈U) := hC'.and he.mem_iff
  obtain ⟨G,hG,hdg,hgd⟩ := mem_residual.mp hD
  refine ⟨U,huh,hu,G,mem_residual.mpr ⟨G,Subset.rfl,hdg,hgd⟩,hdg,?_,
    fun i x hx y hy => himp i x (hG hx).1 y (hG hy).1⟩
  intro x hx
  exact ⟨(hG hx.2).2.mpr hx.1,hSub (hG hx.2).1⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedGenericCut_exists_least
#print axioms InvariantsUniversality.Chapter4.Interval.printedGenericCut_commonIndividualDomain
#print axioms InvariantsUniversality.Chapter4.Interval.printedGenericCut_independentBelow
#print axioms InvariantsUniversality.Chapter4.Interval.printedGenericCut_openPatch
