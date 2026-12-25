import IUHaydonSize

/-! Recover the literal Boolean coordinates from the inverse limit.
The first countably many coordinates form the Cantor factor. Each
subsequent coordinate is the actual digit selected at that split. -/

open Set MeasureTheory TopologicalSpace Cardinal
namespace Haydon
noncomputable section

variable (V : Index → Node)

def coords (x : terminal V) : ℕ ⊕ Index → Bool :=
  Sum.elim ((V ⊥).out.root (atStage V ⊥ x)) (fun i => digit V i x)

theorem coords_continuous : Continuous (coords V) := by
  apply continuous_pi
  intro j
  cases j with
  | inl n =>
    exact (continuous_apply n).comp
      ((V ⊥).out.root.continuous.comp (atStage V ⊥).continuous)
  | inr i => exact (digit V i).continuous

theorem coords_embedding {c : Calendar} {b : Branch}
    (st : ∀ i, Step c b i (fun a => V a.val) (V i)) : Topology.IsClosedEmbedding (coords V) := by
  apply (coords_continuous V).isClosedEmbedding
  intro x y he
  have hd (i : Index) : digit V i x = digit V i y := congrFun he (Sum.inr i)
  apply tail_ext V st ⊥ x y _ (fun k _ _ => hd k)
  apply (V ⊥).point_ext _ _ _ (hd ⊥)
  have hz : (V ⊥).s = Stage.cantor :=
    (st ⊥).base.start ⟨fun a => not_lt_bot (show a.val < ⊥ from a.property)⟩
  have hi : Function.Injective (V ⊥).s.root := by rw [hz]; exact Function.injective_id
  exact hi (funext fun n => congrFun he (Sum.inl n))

/-- With zero off the splitting set every point has countably many
nonzero coordinates. -/
theorem coords_countable {c : Calendar}
    (st : ∀ i, Step c zeroBranch i (fun a => V a.val) (V i)) (x : terminal V) :
    {a | coords V x a ≠ false}.Countable := by
  obtain ⟨j,_,hj⟩ := stops V st ⊥ {atStage V ⊥ x}
    (measurableSet_singleton _) (measure_singleton _)
  have hc : (Iic j).Countable := by
    rw [← Iio_insert]
    exact (indexCountableIio j).to_set.insert _
  refine ((countable_range (Sum.inl (β := Index) (α := ℕ))).union
    (hc.image (Sum.inr (α := ℕ)))).mono ?_
  rintro (n | i) h
  · exact Or.inl (mem_range_self n)
  · refine Or.inr ⟨i,?_,rfl⟩
    change i ≤ j
    apply le_of_not_gt
    intro hi
    apply h
    change (V i).bit (atStage V i x) = false
    rw [(V i).bit_off _ (hj x rfl i hi), (st i).branch]
    rfl

attribute [local instance] terminalMeas terminalBorel

/-- Concrete specialization of the general splitting rules. No
identification of these choices with the 1978 choices is asserted. -/
theorem zero_choice (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (clock : Calendar) (W : Index → Node),
      (∀ i, Step clock zeroBranch i (fun a => W a.val) (W i)) ∧ Coherent id W ∧
      CompactSpace (terminal W) ∧ T2Space (terminal W) ∧
      FirstCountableTopology (terminal W) ∧ #(terminal W) = 𝔠 ∧
      Topology.IsClosedEmbedding (coords W) ∧
      (∀ x, {a | coords W x a ≠ false}.Countable) ∧
      (∃ B : Set (Set (terminal W)), IsTopologicalBasis B ∧ #B = 𝔠) ∧
      (∀ B : Set (Set (terminal W)), IsTopologicalBasis B → 𝔠 ≤ #B) ∧
      ∃ ρ : Measure (terminal W), IsProbabilityMeasure ρ ∧ ρ.Regular ∧
        Marginal W ρ ∧ Cantor.Atomless ρ ∧ ℵ₀ < absoluteMeasuredType ρ ∧
        ∀ η : Measure (terminal W), IsProbabilityMeasure η → η.Regular → η ⟂ₘ ρ →
          MetrizableSpace η.support := by
  obtain ⟨clock,W,st,co,hc,ht,hf,⟨B,hB,hw⟩,ρ,⟨hp,hr,hm,ha,hu,_⟩,_⟩ :=
    actual_limit ch zeroBranch
  have low (U : Set (Set (terminal W))) (hU : IsTopologicalBasis U) : 𝔠 ≤ #U :=
    ch.trans_le (weight_lower ρ hu hU)
  refine ⟨clock,W,st,co,hc,ht,hf,terminal_card W co st,coords_embedding W st,
    coords_countable W st,⟨B,hB,le_antisymm hw (low B hB)⟩,low,ρ,hp,hr,hm,ha,hu,?_⟩
  intro η _ _ hs
  exact zero_support W st hm hs

#print axioms coords_embedding
#print axioms coords_countable
#print axioms zero_choice
end
end Haydon
