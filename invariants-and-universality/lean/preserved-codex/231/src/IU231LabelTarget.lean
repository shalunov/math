import IU231RankReadings
import IU231CategoryRealization

/-! Least-Supports.tex 545–552, 610–622. The target is E_K on Cantor
space. Pull back K's rank by continuous symmetric difference. -/
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology
namespace InvariantsUniversality.Resampling

variable {X : ℕ → Type*} {I K : BitIdeal ℕ} {Γ : RankClass} {α : Ordinal.{0}}

def label (c : ∀ i, X i → Bool) (x : Bank X) : Cantor := fun i => c i (x i)

theorem label_observes (sub : I.sets ⊆ K.sets) (c : ∀ i, X i → Bool) :
    Observes I (label c) K.Rel := by
  intro x y h
  apply K.mono_mem _ (sub h)
  exact fun i hi e => hi (congrArg (c i) e)

theorem target_equiv (K : BitIdeal ℕ) : Equivalence K.Rel :=
  ⟨K.rel_refl, K.rel_symm, K.rel_trans⟩

theorem target_rank (rk : HasRank Γ α K.codes) :
    HasRank Γ α {p : Cantor × Cantor | K.Rel p.1 p.2} := by
  have e : {p : Cantor × Cantor | K.Rel p.1 p.2} =
      (fun p => bitShift p.1 p.2) ⁻¹' K.codes := by
    ext p
    change bitsDiff p.1 p.2 ∈ K.sets ↔ bitsSupport (bitShift p.1 p.2) ∈ K.sets
    suffices bitsDiff p.1 p.2 = bitsSupport (bitShift p.1 p.2) by rw [this]
    ext i
    cases h : p.1 i <;> cases k : p.2 i <;> simp [bitsDiff,bitsSupport,bitShift,h,k]
  rw [e]
  exact rk.preimage continuous_bitShift

variable [∀ i, MeasurableSpace (X i)]

theorem measurable_label {c : ∀ i, X i → Bool} (mc : ∀ i, Measurable (c i)) :
    Measurable (label c) :=
  measurable_pi_iff.mpr fun i => (mc i).comp (measurable_pi_apply i)

theorem category_converse (X : ℕ → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, Nontrivial (X i)] (fin : I.ContainsFinite)
    (sub : I.sets ⊆ K.sets) (rk : HasRank Γ α K.codes) :
    Equivalence K.Rel ∧ HasRank Γ α {p : Cantor × Cantor | K.Rel p.1 p.2} ∧
    ∃ f : Bank X → Cantor, Measurable f ∧ Observes I f K.Rel ∧
      J (residual (Pair X)) f K.Rel = K.sets := by
  obtain ⟨c,m,h⟩ := category_realization X K rk.measurableSet (fun s hs => sub (fin s hs))
  exact ⟨target_equiv K,target_rank rk,label c,measurable_label m,
    label_observes sub c,Set.ext h⟩

#check category_converse
#print axioms label_observes
#print axioms target_equiv
#print axioms target_rank
#print axioms measurable_label
#print axioms category_converse
end InvariantsUniversality.Resampling
