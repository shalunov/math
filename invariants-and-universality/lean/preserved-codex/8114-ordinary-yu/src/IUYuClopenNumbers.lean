import IUYuRecordCheck

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

open Encodable
local notation "R" => ActualTotalRecursiveIn

theorem cons_code (A : ClopenCode) (w : Word) (hw : w ∉ A) (h : ∀ b ∈ A, encode w ≤ encode b) :
    encode (insert w A) = Nat.pair (encode w) (encode A) + 1 := by
  rw [← Finset.cons_eq_insert w A hw]
  change encodeMultiset (w ::ₘ A.val) = Nat.pair (encode w) (encodeMultiset A.val) + 1
  unfold encodeMultiset
  let r := fun a b : Word => encode a ≤ encode b
  let : IsLinearOrder Word r :=
    (RelEmbedding.preimage ⟨encode,encode_injective⟩ (· ≤ ·)).isLinearOrder
  let : DecidableRel r := fun a b => inferInstanceAs (Decidable (encode a ≤ encode b))
  change encode ((w ::ₘ A.val).sort r) = Nat.pair (encode w) (encode (A.val.sort r)) + 1
  rw [Multiset.sort_cons w A.val r h]
  rfl

variable {O : Set (ℕ →. ℕ)} {a b : ℕ → ℕ}
theorem branch_dec {P : ℕ → Prop} [DecidablePred P]
    (h : Check O P) (ha : R O a) (hb : R O b) :
    R O (fun i => if P i then a i else b i) := by
  convert h.branch ha hb using 1
  funext i
  by_cases u : P i <;> simp [u]

def trim (A : ClopenCode) (k : ℕ) : ClopenCode := A.filter fun w => k ≤ encode w

theorem trim_next (A : ClopenCode) (f : ClopenCode → ℕ) (g : ℕ → ℕ → ℕ)
    (h : ∀ C w, w ∉ C → (∀ u ∈ C, encode w ≤ encode u) → f (insert w C) = g (encode w) (f C))
    (k : ℕ) :
    f (trim A k) = if ∃ w ∈ A, encode w = k then g k (f (trim A (k+1)))
      else f (trim A (k+1)) := by
  split
  · rename_i hex
    obtain ⟨w,hw,rfl⟩ := hex
    have he : trim A (encode w) = insert w (trim A (encode w + 1)) := by
      ext u
      simp only [trim,Finset.mem_insert,Finset.mem_filter]
      constructor
      · rintro ⟨hu,he⟩
        rcases he.eq_or_lt with he | he
        exact Or.inl (encode_injective he.symm)
        exact Or.inr ⟨hu,he⟩
      · rintro (rfl|⟨hu,he⟩)
        exact ⟨hw,le_rfl⟩
        exact ⟨hu,Nat.le_of_succ_le he⟩
    rw [he]
    exact h _ _ (by simp [trim]) fun u hu => Nat.le_of_succ_le (Finset.mem_filter.mp hu).2
  · rename_i hn
    congr 1
    ext w
    simp only [trim,Finset.mem_filter]
    exact and_congr_right fun hw => by
      have hh : encode w ≠ k := fun eq => hn ⟨w,hw,eq⟩
      omega

theorem clopen_fold (C : ℕ → ClopenCode) (hb : R O b) (bound : ∀ i w, w ∈ C i → encode w < b i)
    (test : Check O (fun p => ∃ w ∈ C p.unpair.1, encode w = p.unpair.2))
    (f : ClopenCode → ℕ) (g : ℕ → ℕ → ℕ)
    (hg : R O (fun p => g p.unpair.1 p.unpair.2))
    (hf : ∀ A w, w ∉ A → (∀ u ∈ A, encode w ≤ encode u) → f (insert w A) = g (encode w) (f A)) :
    R O (fun i => f (C i)) := by
  let v := fun i n => f (trim (C i) (b i - n))
  let step := fun i n z => if n < b i ∧ (∃ w ∈ C i, encode w = b i - (n+1))
    then g (b i - (n+1)) z else z
  have hv (i : ℕ) : v i (b i) = f (C i) := by simp [v,trim]
  simp_rw [← hv]
  apply loop v step _ _ _ .id hb
  · have h0 (i : ℕ) : v i 0 = f ∅ := by
      have he : trim (C i) (b i) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w h =>
        (Nat.not_le.mpr (bound i w (Finset.mem_filter.mp h).1)) (Finset.mem_filter.mp h).2
      simp [v,he]
    simp_rw [h0]
    exact .const _
  · have hk : R O (fun p => b p.unpair.1 - (p.unpair.2.unpair.1+1)) :=
      .diff (hb.comp .left) (.sum (projL .right) (.const 1))
    have ht := test.reindex (ActualTotalRecursiveIn.pair .left hk)
    simp only [Nat.unpair_pair] at ht
    have h := hg.comp (hk.pair (projR .right))
    simp only [Function.comp_def,Nat.unpair_pair] at h
    convert ((Check.lt (projL .right) (hb.comp .left)).and ht).branch h (projR .right) using 1
    funext p
    simp only [step,Function.comp_apply]
    congr 1
  · intro i n
    by_cases hn : n < b i
    · unfold step v
      rw [show b i - n = b i - (n+1) + 1 by omega,trim_next _ f g hf (b i - (n+1))]
      simp only [hn,true_and]
    simp [v,step,hn,show b i - n = 0 by omega,show b i - (n+1) = 0 by omega]

theorem clopen_numbers (C : ℕ → ClopenCode) (hb : R O b)
    (bound : ∀ i w, w ∈ C i → encode w < b i)
    (test : Check O (fun p => ∃ w ∈ C p.unpair.1, encode w = p.unpair.2)) :
    R O (fun i => encode (C i)) ∧ R O (fun i => (C i).card) :=
  ⟨clopen_fold C hb bound test encode (fun k z => Nat.pair k z + 1)
    (.sum (.pair .left .right) (.const 1)) cons_code,
   clopen_fold C hb bound test Finset.card (fun _ z => z+1)
    (.sum .right (.const 1)) (fun _ _ hw _ => Finset.card_insert_of_notMem hw)⟩

def wordBound (n : ℕ) := ((fun z => Nat.pair 1 z + 1)^[n]) 0

theorem word_bound (w : Word) : encode w ≤ wordBound w.length := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih =>
    rw [encode_list_cons,List.length_cons,wordBound,Function.iterate_succ_apply']
    apply Nat.succ_le_succ
    have hb : encode b ≤ 1 := by cases b <;> decide
    exact (show Monotone (fun i => Nat.pair i (encode w)) from
      (show StrictMono (fun i => Nat.pair i (encode w)) from
        fun _ _ h => Nat.pair_lt_pair_left _ h).monotone) hb |>.trans
          ((show StrictMono (Nat.pair 1) from fun _ _ h =>
            Nat.pair_lt_pair_right _ h).monotone ih)

theorem wordBound_r (ha : R O a) : R O (fun i => wordBound (a i)) := by
  have ht : R O (fun z => Nat.pair 1 z + 1) :=
    .sum (.pair (.const 1) .id) (.const 1)
  have h := ActualTotalRecursiveIn.comp (recursiveIn_iterated_step ht) (ActualTotalRecursiveIn.pair .zero ha)
  simpa only [Function.comp_def,Nat.unpair_pair,wordBound] using h

theorem prefix_r (ha : R O a) (hb : R O b) :
    R O (fun i => encode (tapePrefix (a i).testBit (b i))) := by
  let w := fun i n => tapePrefix (fun k => (a i).testBit (k + (b i - n))) n
  let v := fun i n => encode (w i (min n (b i)))
  have hv (i) : v i (b i) = encode (tapePrefix (a i).testBit (b i)) := by simp [v,w]
  simp_rw [← hv]
  let step := fun i n z => if n < b i then
    Nat.pair (flag ((a i).testBit (b i - (n+1)) = true)) z + 1 else z
  apply loop v step .zero _ _ .id hb
  · have hd := bit (ha.comp (ActualTotalRecursiveIn.left))
      ((hb.comp .left).diff (.sum (projL .right) (.const 1)))
    exact branch_dec (P:=fun p : ℕ => p.unpair.2.unpair.1 < b p.unpair.1) (Check.lt (projL .right) (hb.comp .left))
      (.sum (.pair hd (projR .right)) (.const 1)) (projR .right)
  · intro i n
    by_cases h : n < b i
    · have he : w i (n+1) = (a i).testBit (b i - (n+1)) :: w i n := by
        unfold w tapePrefix
        simp only [List.ofFn_succ,Fin.val_zero,zero_add]
        congr 2
        funext j
        simp only [Fin.val_succ]
        rw [show j.val+1+(b i-(n+1)) = j.val+(b i-n) by omega]
      have heq (d : Bool) : encode d = flag (d = true) := by cases d <;> simp [flag]
      simp only [v,step,h,ite_true,min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h),he,encode_list_cons,heq]
    simp [v,step,h,min_eq_right (le_of_not_gt h),min_eq_right (show b i ≤ n+1 by omega)]

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
