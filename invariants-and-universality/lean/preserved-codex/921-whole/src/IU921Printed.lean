import IU911Pullback
import IU211Capture
import IU921TypicalConstantSelection
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! InvariantChoice.tex, Theorem 9.2.1. Connect the invariant Vietoris
decomposition to the whole-component receiver on the original fair array. -/

open Set Filter Function MeasureTheory TopologicalSpace
open InvariantsUniversality.RowPermutation (C Ω μ)

namespace InvariantsUniversality.TypicalConstantSelection

namespace WholeComponents

/-- Each row has only finitely many bit disagreements. -/
def E₃ (x z : Ω) : Prop := ∀ i, {j | x i j ≠ z i j}.Finite

theorem sub_F {x z : Ω} (h : E₃ x z) : F x z :=
  (F_window _ _).mpr ⟨∅, fun i _ => h i⟩

theorem mask_bound (n : ℕ) (a : C) : RowCore.maskPrefix n a < 2 ^ n := by
  induction n generalizing a with
  | zero => simp [RowCore.maskPrefix]
  | succ n ih =>
    rw [RowCore.maskPrefix, Nat.bit_lt_two_pow_succ_iff]
    exact ih _

def edit (a : C) (m : ℕ) : C := fun j => a j != m.testBit j

theorem edit_range (a b : C) :
    b ∈ range (edit a) ↔ {j | a j ≠ b j}.Finite := by
  constructor
  · rintro ⟨m,rfl⟩
    refine (finite_Iio m).subset fun j hj => ?_
    by_contra hn
    have le : m ≤ j := le_of_not_gt hn
    exact hj (by simp [edit, Nat.testBit_eq_false_of_lt (le.trans_lt Nat.lt_two_pow_self)])
  · intro h
    obtain ⟨k,hk⟩ := h.bddAbove
    let d : C := fun j => a j != b j
    refine ⟨RowCore.maskPrefix (k+1) d, funext fun j => ?_⟩
    by_cases hj : j < k+1
    · rw [edit, RowCore.maskPrefix_bit hj]
      unfold d
      cases a j <;> cases b j <;> rfl
    · have e : a j = b j := by
        by_contra he
        exact hj (Nat.lt_succ_of_le (hk he))
      have lt := (mask_bound (k+1) d).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj))
      simp [edit, Nat.testBit_eq_false_of_lt lt,e]

/-- The row index is part of every entry. Equality of the two ranges
therefore compares corresponding rows, even when some rows coincide. -/
def tagged (x : Ω) (p : ℕ × ℕ) : ℕ × C := (p.1, edit (x p.1) p.2)

theorem tagged_mem (x : Ω) (i : ℕ) (b : C) :
    (i,b) ∈ range (tagged x) ↔ {j | x i j ≠ b j}.Finite := by
  rw [← edit_range]
  constructor
  · rintro ⟨⟨k,m⟩,h⟩
    change (k,edit (x k) m) = (i,b) at h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact ⟨m,he⟩
  · rintro ⟨m,rfl⟩
    exact ⟨(i,m),rfl⟩

theorem tagged_subset {x z : Ω} (h : E₃ x z) : range (tagged x) ⊆ range (tagged z) := by
  rintro ⟨i,b⟩ hb
  rw [tagged_mem] at hb ⊢
  refine ((h i).union hb).subset fun j hj => ?_
  exact or_iff_not_imp_left.mpr fun he eq => hj ((not_not.mp he).symm.trans eq)

theorem tagged_reduction (x z : Ω) : E₃ x z ↔ range (tagged x) = range (tagged z) := by
  constructor
  · intro h
    exact Subset.antisymm (tagged_subset h) (tagged_subset fun i =>
      (h i).subset fun _ e => Ne.symm e)
  · intro h i
    apply (tagged_mem x i (z i)).mp
    rw [h,tagged_mem]
    simp

theorem classifiable : OrbitCompact.Classifiable E₃ := by
  let c := embeddingReal (ℕ × C)
  let f := fun x => c ∘ tagged x ∘ Nat.unpair
  have mf : Measurable f := by
    apply Measurable.of_eval
    intro n
    apply (measurable_embeddingReal (ℕ × C)).comp
    apply measurable_const.prodMk
    apply Measurable.of_eval
    intro j
    exact (measurable_of_finite (fun a : Bool => a != (Nat.unpair n).2.testBit j)).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply (Nat.unpair n).1))
  refine OrbitCompact.ranges_to_structures E₃ f mf fun x z => ?_
  unfold f
  rw [range_comp c,range_comp c,Nat.surjective_unpair.range_comp,
    Nat.surjective_unpair.range_comp,tagged_reduction]
  exact (image_injective.mpr (measurableEmbedding_embeddingReal (ℕ × C)).injective).eq_iff.symm

local instance compactMeas : MeasurableSpace (Compacts Baire) := borel _
local instance compactBorel : BorelSpace (Compacts Baire) := ⟨rfl⟩

open scoped Classical

noncomputable def hits (U : ℕ → Set Baire) (K : Compacts Baire) : C :=
  fun n => if ((K : Set Baire) ∩ U n).Nonempty then true else false

theorem hits_measurable {U : ℕ → Set Baire} (hU : IsTopologicalBasis (range U)) :
    Measurable (hits U) := by
  apply Measurable.of_eval
  intro n
  exact Measurable.ite (Compacts.isOpen_inter_nonempty_of_isOpen
    (hU.isOpen (mem_range_self n))).measurableSet measurable_const measurable_const

theorem hits_subset {U : ℕ → Set Baire} (hU : IsTopologicalBasis (range U))
    {K L : Compacts Baire} (e : hits U K = hits U L) : (K : Set Baire) ⊆ L := by
  intro y hy
  by_contra hn
  obtain ⟨_,⟨i,rfl⟩,hi,sub⟩ := hU.exists_subset_of_mem_open
    (show y ∈ (L : Set Baire)ᶜ from hn) L.isCompact.isClosed.isOpen_compl
  have a : ((K : Set Baire) ∩ U i).Nonempty := ⟨y,hy,hi⟩
  have b : ¬ ((L : Set Baire) ∩ U i).Nonempty := fun ⟨_,hl,hu⟩ => sub hu hl
  have he := congrFun e i
  simp [hits,a,b] at he

theorem hits_injective {U : ℕ → Set Baire} (hU : IsTopologicalBasis (range U)) :
    Injective (hits U) :=
  fun _ _ e => Compacts.ext (Subset.antisymm (hits_subset hU e) (hits_subset hU e.symm))

/-- Defined on all codes, with the empty set as the off-range value. -/
noncomputable def decodeCompact (U : ℕ → Set Baire) (v : C) : Set Baire :=
  if v ∈ range (hits U) then (invFun (hits U) v : Compacts Baire) else ∅

theorem decode_hits {U : ℕ → Set Baire} (hU : IsTopologicalBasis (range U))
    (K : Compacts Baire) : decodeCompact U (hits U K) = (K : Set Baire) := by
  rw [decodeCompact,ite_eq_left (mem_range_self K),leftInverse_invFun (hits_injective hU) K]

/-- Pad a global enumeration at position zero for either typicality law. -/
theorem global_listed (L : Filter Ω) (b : ℕ → Ω → C) (mb : ∀ n, Measurable (b n)) :
    RowCore.Listed L (fun x => range (fun n => b n x)) := by
  let k : RowCore.Bank := fun n x => Nat.casesOn n RowCore.missing (fun i => RowCore.tag (b i x))
  refine ⟨fun _ => countable_range _,k,?_,Eventually.of_forall fun x => ?_⟩
  · intro n
    cases n with
    | zero => exact measurable_const
    | succ n => exact RowCore.tag_m.comp (mb n)
  · change (range fun n => Nat.casesOn n RowCore.missing (fun i => RowCore.tag (b i x))) =
      insert RowCore.missing (RowCore.tag '' range (fun n => b n x))
    rw [Nat.range_casesOn,singleton_union,← range_comp]
    rfl

/-- Pass the very same codes and interpretation to both capture theorems. -/
theorem labels_of_decomposition {P : Set (Ω × Baire)}
    (d : OrbitCompact.Decomposes E₃ P) : Labels P := by
  obtain ⟨D,mD,cov,inv⟩ := d
  obtain ⟨U,hU⟩ := exists_seq_basis Baire
  let b : ℕ → Ω → C := fun n x => hits U (D n x)
  let A : RowCore.Family := fun x => range (fun n => b n x)
  have listed (L : Filter Ω) : RowCore.Listed L A :=
    global_listed L b (fun n => (hits_measurable hU).comp (mD n))
  have changes : RowCore.BitChanges A := by
    intro x z h
    change range (hits U ∘ fun n => D n x) = range (hits U ∘ fun n => D n z)
    rw [range_comp,range_comp,inv x z h]
  have cover (x : Ω) : Prod.mk x ⁻¹' P = ⋃ v ∈ A x, decodeCompact U v := by
    rw [← cov x]
    unfold A
    rw [biUnion_range]
    exact iUnion_congr fun n => (decode_hits hU (D n x)).symm
  refine ⟨A,decodeCompact U,fun L hL => ⟨(listed L).regular,?_,Eventually.of_forall cover⟩⟩
  rcases hL with rfl | hL
  · exact RowCore.prob_bit_capture (listed _) changes
  · rw [mem_singleton_iff] at hL
    subst L
    exact RowCore.cat_bit_capture (listed _) changes

theorem labels {P : Set (Ω × Baire)} (hP : MeasurableSet P)
    (hF : FieldInvariant F P) (hK : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P)) : Labels P :=
  labels_of_decomposition (OrbitCompact.invariant_compact_decomposition classifiable hP
    (fun x z h => hF x z (sub_F h)) hK)

end WholeComponents

theorem printed_9_2_1
    (P : Set (Ω × Baire)) (hP : MeasurableSet P)
    (hF : FieldInvariant F P)
    (hK : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    (hne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty) :
    (∀ s : Ω → Baire, Measurable s →
      (∀ z : Ω, (z, s z) ∈ P) →
      (∀ᵐ p ∂μ.prod μ, (p.1, s p.2) ∈ P) ∧
      (∀ᶠ p in residual (Ω × Ω), (p.1, s p.2) ∈ P)) ∧
    (∃ y : Baire, (∀ᵐ x ∂μ, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) ∧
    (∃ y : Baire, (∀ᶠ x in residual Ω, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) :=
  selection_of_labels P hF hK hne (WholeComponents.labels hP hF hK)

end InvariantsUniversality.TypicalConstantSelection
