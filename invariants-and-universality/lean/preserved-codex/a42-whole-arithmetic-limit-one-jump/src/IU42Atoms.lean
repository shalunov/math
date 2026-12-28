/-
The checked 64-column contraction in the public monograph supplies the
expansion inequality needed here. For sets determined by the stable
rounded vector, a mass above 1/16 is necessarily above 1/8. Applying
this gap to cumulative level sets produces a nested sequence of large
cells even though the coordinate range is countable.
-/
import IU42Round

open Set MeasureTheory
open InvariantsUniversality.SmoothFiber9416.SteiferActualColumns
set_option autoImplicit false
noncomputable section
namespace IUA42.Round

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → SeqNat}

def Saturated (Q : Ω → SeqNat) (A : Set Ω) : Prop :=
  ∀ x ∈ A, ∀ y, Q y = Q x → y ∈ A

def Gap (μ : Measure Ω) (Q : Ω → SeqNat) : Prop :=
  ∀ A, MeasurableSet A → Saturated Q A → 1/16 < μ.real A → 1/8 < μ.real A

theorem gap_of_stability {Q : LogicalColumnTape → SeqNat} {R : Set LogicalColumnTape}
    (hR : MeasurableSet R) (hr : 63/64 < actualLogicalHaar.real R)
    (hs : ∀ x ∈ R, ∀ i, Q (logicalShuffledChild i x) = Q x) :
    Gap actualLogicalHaar Q := by
  classical
  intro A hA hsat hbig
  by_contra! hsmall
  have hsub : A ⊆ logicalThirtyTwoHits A ∪ Rᶜ := by
    intro x hx
    by_cases he : x ∈ R
    · left
      have hall (i) : logicalShuffledChild i x ∈ A := hsat x hx _ (hs x he i)
      have hfull : countActualLogicalChildren A x = 64 := by
        simp [countActualLogicalChildren,hall]
      change 32 ≤ countActualLogicalChildren A x
      rw [hfull]
      decide
    · exact Or.inr he
  have hle := (measureReal_mono (μ := actualLogicalHaar) hsub).trans (measureReal_union_le _ _)
  rw [measureReal_compl hR,probReal_univ] at hle
  have hc := actualSteiferBorelThirtyTwoContraction A hA hsmall
  linarith

def Large (μ : Measure Ω) (Q : Ω → SeqNat) (A : Set Ω) :=
  MeasurableSet A ∧ Saturated Q A ∧ 1/8 < μ.real A

theorem slice {A : Set Ω} (hA : Large μ Q A) (hQ : Measurable Q) (hgap : Gap μ Q)
    (n : ℕ) : ∃ v, Large μ Q {x | x ∈ A ∧ Q x n = v} := by
  classical
  let C := fun k : ℕ => {x | x ∈ A ∧ Q x n ≤ k}
  have hC (k) : MeasurableSet (C k) :=
    mAnd hA.1 (mArg ((measurable_pi_apply n).comp hQ) fun v => v ≤ k)
  have hs (k) : Saturated Q (C k) :=
    fun x hx y hy => ⟨hA.2.1 x hx.1 y hy,by rw [hy]; exact hx.2⟩
  have hmono : Monotone C :=
    fun _ _ h _ hx => ⟨hx.1,le_trans hx.2 h⟩
  have hcov : (⋃ k, C k) = A := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hx⟩ => hx.1,fun hx => ⟨Q x n,hx,le_rfl⟩⟩
  have hex : ∃ k, 1/16 < μ.real (C k) :=
    Prob.large_stage hmono (by rw [hcov]; exact lt_trans (by norm_num) hA.2.2)
  let v := Nat.find hex
  have hv := hgap (C v) (hC v) (hs v) (Nat.find_spec hex)
  let B := {x | x ∈ A ∧ Q x n = v}
  have hm : MeasurableSet B :=
    mAnd hA.1 (measurableSet_eq_fun ((measurable_pi_apply n).comp hQ) measurable_const)
  have hb : Saturated Q B :=
    fun x hx y hy => ⟨hA.2.1 x hx.1 y hy,by rw [hy]; exact hx.2⟩
  refine ⟨v,hm,hb,hgap B hm hb ?_⟩
  by_cases he : v = 0
  · have heq : C v = B := by ext x; simp [C,B,he]
    rw [← heq]
    exact lt_trans (by norm_num) hv
  · have hprev : μ.real (C (v-1)) ≤ 1/16 :=
      le_of_not_gt (Nat.find_min hex (show v-1 < v by omega))
    have hsub : C v ⊆ C (v-1) ∪ B := by
      intro x hx
      by_cases ht : Q x n = v
      · exact Or.inr ⟨hx.1,ht⟩
      · have hh := hx.2
        exact Or.inl ⟨hx.1,by omega⟩
    have hu := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    linarith

theorem atom (hQ : Measurable Q) (hgap : Gap μ Q) :
    ∃ D : Set Ω, MeasurableSet D ∧ 0 < μ.real D ∧ ∃ q : SeqNat, ∀ x ∈ D, ∀ n, Q x n = q n := by
  let C := {A : Set Ω // Large μ Q A}
  have h0 : Large μ Q univ :=
    ⟨MeasurableSet.univ,fun _ _ _ _ => Set.mem_univ _,by rw [probReal_univ]; norm_num⟩
  have hstep (n : ℕ) (s : C) : ∃ v, Large μ Q {x | x ∈ s.val ∧ Q x n = v} :=
    slice s.property hQ hgap n
  choose v hv using hstep
  let next := fun n (s : C) => (⟨_,hv n s⟩ : C)
  let seq : ℕ → C := Nat.rec (⟨univ,h0⟩ : C) next
  let P : ℕ → Set Ω := fun n => (seq n).val
  have hsucc (n : ℕ) : P (n+1) = {x | x ∈ P n ∧ Q x n = v n (seq n)} := rfl
  have hm (n) : MeasurableSet (P n) := (seq n).property.1
  have ha : Antitone P := antitone_nat_of_succ_le fun n x hx =>
    (show x ∈ P n ∧ Q x n = v n (seq n) from hx).1
  have hl : (1:ℝ)/8 ≤ μ.real (⋂ n, P n) :=
    Prob.large_inter hm ha (fun n => (seq n).property.2.2.le)
  refine ⟨⋂ n, P n,MeasurableSet.iInter hm,lt_of_lt_of_le (by norm_num) hl,
    fun n => v n (seq n),fun x hx n => ?_⟩
  have hh := Set.mem_iInter.mp hx (n+1)
  rw [hsucc] at hh
  exact hh.2

end IUA42.Round
