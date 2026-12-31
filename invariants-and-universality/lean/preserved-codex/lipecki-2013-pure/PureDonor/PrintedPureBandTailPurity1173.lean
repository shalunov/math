import PureDonor.PrintedPureBandStoneCube1173

open Set Function Filter MeasureTheory Topology
open scoped ENNReal

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
variable {Ω : Type*} {m n r : MeasurableSpace Ω}

/-- A raw positive charge is pure when every countably additive
positive minorant vanishes on every original measurable event. -/
def RawPurePositive (d : FinitePositiveEventCharge (rawSigmaAlgebra r)) : Prop :=
  ∀ e : FinitePositiveEventCharge (rawSigmaAlgebra r),
    (∀ u, e.value u ≤ d.value u) → @RawChargeCountablyAdditive Ω r e → ∀ u, e.value u = 0

theorem rawPurePositive_of_zero_tail_complements (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS r (V j)) (hdj : Pairwise (Disjoint on V))
    (d : FinitePositiveEventCharge (rawSigmaAlgebra r))
    (hTail : ∀ N, rawSigmaValue d (rawPureTail V N)ᶜ (rawPureTail_measurable V hV N).compl = 0) :
    RawPurePositive d := by
  intro e he hca
  obtain ⟨ν,hν⟩ := hca
  have h0 (N : ℕ) : ν (rawPureTail V N)ᶜ = 0 := by
    let a : (rawSigmaAlgebra r).Event := ⟨_,(rawPureTail_measurable V hV N).compl⟩
    exact (hν a).trans (le_antisymm ((he a).trans_eq (hTail N)) bot_le)
  have hUnion : (⋃ N, (rawPureTail V N)ᶜ) = (univ : Set Ω) := by
    rw [←compl_iInter,rawPureTail_iInter_eq_empty V hdj,compl_empty]
  have hν₀ : ν = 0 := Measure.measure_univ_eq_zero.mp (hUnion ▸ measure_iUnion_null h0)
  exact fun u => (hν u).symm.trans (by simp [hν₀])

local instance rawPureProofBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance rawPureProofBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- Radon regularity on the Stone space is not raw countable additivity;
a nonzero Radon law carried by the Stone tail represents a pure charge. -/
theorem rawPurePositive_of_stoneTail_carried (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS (m ⊔ n) (V j)) (hdj : Pairwise (Disjoint on V))
    (ν : CompactRadonFiniteMeasure (RawPureJoinStone m n))
    (hTail : (ν.1 : Measure (RawPureJoinStone m n)) (rawPureStoneTail V hV)ᶜ = 0) :
    RawPurePositive (radonRawCharge ν) := by
  apply rawPurePositive_of_zero_tail_complements V hV hdj
  intro N
  change (ν.1 : Measure (RawPureJoinStone m n))
    (rawStoneHat (rawSigmaAlgebra (m ⊔ n)) ⟨(rawPureTail V N)ᶜ,(rawPureTail_measurable V hV N).compl⟩) = 0
  let u : (rawSigmaAlgebra (m ⊔ n)).Event := ⟨rawPureTail V N,rawPureTail_measurable V hV N⟩
  have h₀ : (ν.1 : Measure (RawPureJoinStone m n)) (rawPureStoneTailCell V hV N)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (iInter_subset (rawPureStoneTailCell V hV) N)) hTail
  exact (congrArg (fun C : Set (RawPureJoinStone m n)=> (ν.1 : Measure (RawPureJoinStone m n)) C)
    (rawStoneHat_compl (rawSigmaAlgebra (m ⊔ n)) u)).trans h₀

variable {I : Type*}

/-- Fix any selected bank of actual Stone column values. The simultaneous
conditions are closed even when their index set is uncountable. -/
def rawPureStoneTag (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) (pick : I → RawPureCubeColumn) (tag : I → Bool) :
    Set (RawPureJoinStone m n) :=
  ⋂ i, {z | z.1 (rawPureStoneColumnToken V hV A (pick i))=tag i}

theorem rawPureStoneTag_closed (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) (pick : I → RawPureCubeColumn) (tag : I → Bool) :
    IsClosed (rawPureStoneTag V hV A pick tag) :=
  isClosed_iInter fun i=>isClosed_eq
    ((continuous_apply (rawPureStoneColumnToken V hV A (pick i))).comp continuous_subtype_val)
    continuous_const

theorem rawPureStoneTag_disjoint (V : ℕ → Set Ω) (hV : ∀ j, RawMS (m ⊔ n) (V j))
    (A : ℕ → RawPureCubeColumn → Bool) (pick : I → RawPureCubeColumn) :
    Pairwise (Disjoint on rawPureStoneTag V hV A pick) := by
  intro s t hst
  refine Set.disjoint_left.mpr (fun _ hs ht => hst (funext fun i=>?_))
  exact (Set.mem_iInter.mp hs i).symm.trans (Set.mem_iInter.mp ht i)

theorem rawPureStoneTaggedLaws_pairwise_singular (V : ℕ → Set Ω)
    (hV : ∀ j, RawMS (m ⊔ n) (V j)) (A : ℕ → RawPureCubeColumn → Bool)
    (pick : I → RawPureCubeColumn) (ν : (I → Bool) → Measure (RawPureJoinStone m n))
    (hTag : ∀ tag, ν tag (rawPureStoneTag V hV A pick tag)ᶜ = 0) :
    Pairwise (fun s t => ν s ⟂ₘ ν t) := by
  intro s t hst
  refine ⟨rawPureStoneTag V hV A pick t,(rawPureStoneTag_closed V hV A pick t).measurableSet,?_,hTag t⟩
  refine measure_mono_null ?_ (hTag s)
  exact fun _ h ht => Set.disjoint_left.mp (rawPureStoneTag_disjoint V hV A pick hst) ht h

#print axioms rawPurePositive_of_stoneTail_carried
#print axioms rawPureStoneTaggedLaws_pairwise_singular

end
end InvariantsAndUniversality.MeasureGeometry
