import IU231LabelTarget
import IU231MeasureLabels
import IU231CircleCover
import IU231FairProduct

/-! Least-Supports.tex 545–555 and 623–632. Full comparison gives
membership of the random disagreement support under its actual product
law. Its finitely many translated versions cover the tested mask. -/
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology
namespace InvariantsUniversality.Resampling

variable {X : ℕ → Type*} {I K : BitIdeal ℕ} {Γ : RankClass} {α : Ordinal.{0}}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

def Separated : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∃ D : Set (X i), MeasurableSet D ∧
  δ ≤ (μ i).real D ∧ (μ i).real D ≤ 1 - δ

theorem probability_labels_readback (mk : K.Borel)
    (c : ∀ i, X i → Bool) (mc : ∀ i, Measurable (c i))
    (δ : ℝ) (hδ : 0 < δ)
    (bound : ∀ i, δ ≤ (μ i).real ((c i) ⁻¹' {true}) ∧
      (μ i).real ((c i) ⁻¹' {true}) ≤ 1 - δ) :
    J (ae (pairLaw μ)) (label c) K.Rel = K.sets := by
  apply Subset.antisymm _ (source_subset (label_observes (I := K) Subset.rfl c) _)
  intro a ha
  obtain ⟨ν,d,p,hd,hq,off,law⟩ := measure_labels_product μ c mc δ hδ bound a
  let _ : ∀ n, IsProbabilityMeasure (ν n) := p
  apply circle_cover_mem K mk a ν d hd hq off
  apply reflect_ae law (show NullMeasurableSet K.codes (Measure.infinitePi ν)
    from MeasurableSet.nullMeasurableSet mk)
  filter_upwards [show event (label c) K.Rel a ∈ ae (pairLaw μ) from ha] with z hz
  let x := label c z.1
  let y := label c (splice a z.1 z.2)
  change bitsSupport (fun i => xor (x i) (y i)) ∈ K.sets
  have e : bitsSupport (fun i => xor (x i) (y i)) = bitsDiff x y := by
    ext i
    change xor (x i) (y i) = true ↔ x i ≠ y i
    cases x i <;> cases y i <;> decide
  rw [e]
  exact hz

theorem probability_converse (sep : Separated μ)
    (sub : I.sets ⊆ K.sets) (rk : HasRank Γ α K.codes) :
    Equivalence K.Rel ∧ HasRank Γ α {p : Cantor × Cantor | K.Rel p.1 p.2} ∧
    ∃ f : Bank X → Cantor, Measurable f ∧ Observes I f K.Rel ∧
      J (ae (pairLaw μ)) f K.Rel = K.sets := by
  obtain ⟨δ,hδ,h⟩ := sep
  choose D mD bd using h
  let c (i : ℕ) (x : X i) := decide (x ∈ D i)
  have mc (i : ℕ) : Measurable (c i) := measurable_bit_code (P := fun x => x ∈ D i) (mD i)
  refine ⟨target_equiv K,target_rank rk,label c,measurable_label mc,
    label_observes sub c,probability_labels_readback μ rk.measurableSet c mc δ hδ ?_⟩
  intro i
  have e : (c i) ⁻¹' {true} = D i := by ext x; simp [c]
  rw [e]
  exact bd i

/-- The two readings on the very same continuous function. -/
theorem fair_joint_identity (fin : I.ContainsFinite)
    (sub : I.sets ⊆ K.sets) (rk : HasRank Γ α K.codes) :
    Equivalence K.Rel ∧ HasRank Γ α {p : Cantor × Cantor | K.Rel p.1 p.2} ∧
    Continuous (id : Cantor → Cantor) ∧ Observes (X := fun _ => Bool) I id K.Rel ∧
    J (X := fun _ => Bool) (residual CantorPair) id K.Rel = K.sets ∧
    J (X := fun _ => Bool) (ae (JPCube.fairHaar.prod JPCube.fairHaar)) id K.Rel = K.sets := by
  refine ⟨target_equiv K,target_rank rk,continuous_id,fun _ _ h => sub h,
    Set.ext (category_identity_readback K rk.measurableSet (fun s hs => sub (fin s hs))),?_⟩
  rw [fairHaar_eq_infinitePi]
  apply probability_labels_readback (fun _ => fairBitLaw) rk.measurableSet
    (fun _ => id) (fun _ => measurable_id) (1 / 2) (by norm_num)
  intro i
  change 1 / 2 ≤ fairBitLaw.real {true} ∧ fairBitLaw.real {true} ≤ 1 - 1 / 2
  rw [fairBitLaw_true]
  norm_num

#check probability_converse
#check fair_joint_identity
#print axioms probability_labels_readback
#print axioms probability_converse
#print axioms fair_joint_identity
end InvariantsUniversality.Resampling
