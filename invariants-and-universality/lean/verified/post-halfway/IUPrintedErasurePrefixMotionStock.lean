import IUPrintedErasurePrefixReadsStock
import IUPrintedErasureRepeatRostersStock
import IUPrintedPairedMatchingTopologyStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000

variable {b : Ordinal.{u}} {r : Rank b}

abbrev PrefixMotion (r : Rank b) := Before r→Equiv.Perm ℕ
abbrev SlotRequirements (r : Rank b) := List (Before r×ℕ×ℕ)

open InvariantsUniversality.PolishPermutation

scoped instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
scoped instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish
scoped instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
scoped instance (r : Rank b) : MeasurableSpace (PrefixMotion r) := borel _
scoped instance (r : Rank b) : BorelSpace (PrefixMotion r) := ⟨rfl⟩

def slotCylinder (C : SlotRequirements r) : Set (PrefixMotion r) :=
  {g | ∀ p∈C,g p.1 p.2.1=p.2.2}

theorem slotCylinder_open (C : SlotRequirements r) : IsOpen (slotCylinder C) := by
  have eq : slotCylinder C=⋂ p∈C.toFinset, (fun g : PrefixMotion r=>g p.1 p.2.1) ⁻¹' {p.2.2} :=
    Set.ext fun _=>by simp [slotCylinder]
  rw [eq]
  exact C.toFinset.finite_toSet.isOpen_biInter fun p _=>
    (isOpen_discrete _).preimage ((continuous_perm_apply p.2.1).comp (continuous_apply p.1))

theorem slotCylinder_basis (r : Rank b) : IsTopologicalBasis (range (@slotCylinder b r)) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨C,rfl⟩
    exact slotCylinder_open C
  · intro g U hg hU
    obtain ⟨F,V,hV,sub⟩ := isOpen_pi_iff.mp hU g hg
    have A (q : Before r) : ∃ (n : ℕ) (v : Fin n→ℕ),
        g q∈tupleCylinder v ∧ (q∈F→tupleCylinder v⊆V q) := by
      by_cases h : q∈F
      · obtain ⟨_,⟨n,v,rfl⟩,hv,sub⟩ := tupleCylinder_basis.exists_subset_of_mem_open
          (hV q h).2 (hV q h).1
        exact ⟨n,v,hv,fun _=>sub⟩
      · exact ⟨0,Fin.elim0,fun i=>Fin.elim0 i,fun h'=>False.elim (h h')⟩
    choose n v hm hs using A
    let C : SlotRequirements r := F.toList.flatMap (fun q=>List.ofFn (fun i : Fin (n q)=>(q,v q i,i.1)))
    refine ⟨slotCylinder C,mem_range_self C,?_,?_⟩
    · intro p hp
      obtain ⟨q,_,h⟩ := List.mem_flatMap.mp hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact hm q i
    · intro z hz
      apply sub
      intro q hq
      apply hs q hq
      intro i
      exact hz _ (List.mem_flatMap.mpr ⟨q,Finset.mem_toList.mpr hq,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)

theorem slotCylinder_countable [Countable (Rank b)] (r : Rank b) :
    (range (@slotCylinder b r)).Countable := countable_range _

def translateSlots (π : PrefixMotion r) (C : SlotRequirements r) : SlotRequirements r :=
  C.map fun p=>(p.1,π p.1 p.2.1,p.2.2)

def rightSubst (π : PrefixMotion r) : PrefixMotion r ≃ₜ PrefixMotion r where
  toFun := fun g q=>(π q).trans (g q)
  invFun := fun g q=>(π q).symm.trans (g q)
  left_inv := fun g=>by funext q; ext i; simp
  right_inv := fun g=>by funext q; ext i; simp
  continuous_toFun := continuous_pi fun q=>by
    change Continuous fun g : PrefixMotion r=>(g q) * π q
    exact (continuous_apply q).mul continuous_const
  continuous_invFun := continuous_pi fun q=>by
    change Continuous fun g : PrefixMotion r=>(g q) * (π q).symm
    exact (continuous_apply q).mul continuous_const

theorem slotCylinder_translate (π : PrefixMotion r) (C : SlotRequirements r) :
    slotCylinder (translateSlots π C) = rightSubst π ⁻¹' slotCylinder C := by
  ext g
  change (∀ p∈C.map (fun p=>(p.1,π p.1 p.2.1,p.2.2)),g p.1 p.2.1=p.2.2) ↔
    (∀ p∈C,g p.1 (π p.1 p.2.1)=p.2.2)
  constructor
  · exact fun h p hp=>h _ (List.mem_map_of_mem hp)
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h q hq

def fullPrefixMotion (r : Rank b) (g : PrefixMotion r) (q : Rank b) : Equiv.Perm ℕ :=
  if h : q.1<r.1 then g ⟨q,h⟩ else Equiv.refl _

def pushPrefix (g : PrefixMotion r) (p : ShortRaw r) : ShortRaw r :=
  cutRaw r (rewriteRaw (fun q=>(fullPrefixMotion r g q).symm) (padRaw r p))

def pushLetter (g : PrefixMotion r) (u : RawLetter r) : RawLetter r :=
  fun P=>u (rewriteRecord (fun q=>(fullPrefixMotion r g q).symm) P)

theorem pad_pushPrefix (g : PrefixMotion r) (p : ShortRaw r) :
    padRaw r (pushPrefix g p)=rewriteRaw (fun q=>(fullPrefixMotion r g q).symm) (padRaw r p) := by
  funext q i P
  by_cases h : q.1<r.1
  · simp only [padRaw,pushPrefix,cutRaw,dite_eq_left h]
  · simp only [padRaw,rewriteRaw,dite_eq_right h]

theorem readLetterOn_pushPrefix (g : PrefixMotion r) (p : ShortRaw r)
    (x : RawPlacementPresentation b) (i : ℕ) :
    readLetterOn (pushPrefix g p) x i = pushLetter g (readLetterOn p x i) := by
  funext P
  rw [Bool.eq_iff_iff]
  simp only [readLetterOn,pushLetter,decide_eq_true_eq,pad_pushPrefix]
  have h (Q : PlacementRecord r) :=
    recordMatch_rewrite_left (fun q=>(fullPrefixMotion r g q).symm)
      (fun q=>letterEq_rewrite_left _ (fun t=>(fullPrefixMotion r g t).symm.surjective) (padRaw r p) x q.1)
      P Q
  exact ⟨fun ⟨Q,hq,H⟩=>⟨Q,hq,(h Q).mp H⟩,fun ⟨Q,hq,H⟩=>⟨Q,hq,(h Q).mpr H⟩⟩

theorem pushPrefix_isPrefixRoster (g : PrefixMotion r) {p : ShortRaw r}
    {x : RawPlacementPresentation b} (h : isPrefixRoster p x) :
    isPrefixRoster (pushPrefix g p) x := by
  intro q
  rw [PlacementRosterLe,PlacementRosterLe,pad_pushPrefix]
  let f (t : Rank b) : ℕ→ℕ := (fullPrefixMotion r g t).symm
  have hf (t : Rank b) : Surjective (f t) := (fullPrefixMotion r g t).symm.surjective
  constructor
  · intro i
    obtain ⟨j,hij⟩ := (h q).1 (f q.1 i)
    exact ⟨j,(letterEq_rewrite_left f hf (padRaw r p) x q.1 i j).mpr hij⟩
  · intro j
    obtain ⟨i,hji⟩ := (h q).2 j
    obtain ⟨t,ht⟩ := hf q.1 i
    exact ⟨t,(letterEq_rewrite_right f hf x (padRaw r p) q.1 j t).mpr (by simpa only [ht] using hji)⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.slotCylinder_basis
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.readLetterOn_pushPrefix
