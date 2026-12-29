import RR.Tables
import RR.Closure

open Set MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Enum RR.Transport
namespace RR.Mass
noncomputable section
open scoped Classical Topology

def size (m n : ℕ) := ((Finset.range n).filter (fun i => i ∈ mask m)).card

theorem size_num {f g : ℕ → ℕ} (a : Num f) (b : Num g) : Num (fun i => size (f i) (g i)) := by
  intro O
  apply loop size (fun m n v => if n ∈ mask m then v+1 else v)
    (by simpa [size] using (ActualTotalRecursiveIn.zero (O:=O))) _ _ (a O) (b O)
  · exact (bit .left (projL .right)).branch (.sum (projR .right) (.const 1)) (projR .right)
  intro i n
  by_cases h : n ∈ mask i
  · simp [size,Finset.range_add_one,Finset.filter_insert,h]
  simp [size,Finset.range_add_one,Finset.filter_insert,h]

theorem count_test {P : Record → ℕ → ℕ → Prop} {f a b : ℕ → ℕ}
    (h : Test (fun X p => P X p.unpair.1 p.unpair.2)) (hf : Num f) (ha : Num a) (hb : Num b) :
    Test (fun X i => a i < b i * ((Finset.range (f i)).filter (fun j => P X i j)).card) := by
  let T (X : Record) (i m : ℕ) := a i < b i * size m (f i) ∧ ∀ j ∈ mask m, P X i j
  have t : Test (fun X p => T X p.unpair.1 p.unpair.2) := by
    apply Test.and (test_check fun O => Check.lt ((ha O).comp .left)
      (product ((hb O).comp .left) (size_num (fun _ => .right) (fun U => (hf U).comp .left) O)))
    apply Test.small _ (fun _ => .right)
    simpa only [Nat.unpair_pair] using h.sub (fun _ => .pair (projL .left) .right)
  apply (test_ex (U:=T) t).congr
  intro X i
  constructor
  · rintro ⟨m,u,v⟩
    apply u.trans_le
    apply Nat.mul_le_mul_left
    exact Finset.card_le_card (Finset.monotone_filter_right _ (fun j _ hj => v j hj))
  intro u
  obtain ⟨m,hm⟩ := finite_mask ((Finset.range (f i)).filter (fun j => P X i j))
  have e : (Finset.range (f i)).filter (fun j => j ∈ mask m) =
      (Finset.range (f i)).filter (fun j => P X i j) := by
    ext j
    simp [hm]
  exact ⟨m,by unfold size; rwa [e],fun j hj => (Finset.mem_filter.mp (hm ▸ hj)).2⟩

def partialGraph (r : Tape) (n : ℕ) : Record := {p | p.unpair.1 < n ∧ p ∈ graph r}

def cells (P : Record → ℕ → Prop) (X : Record) (k n : ℕ) : Set Tape :=
  {r | P (columns X (partialGraph r n)) k}

def event (P : Record → ℕ → Prop) (X : Record) (k : ℕ) : Set Tape :=
  {r | P (columns X (graph r)) k}

variable {P : Record → ℕ → Prop}
theorem cells_mono (h : Test P) (X : Record) (k : ℕ) : Monotone (cells P X k) := by
  intro n m l r u
  apply (h.1 k).up (x:=columns X (partialGraph r n)) _ u
  rintro _ (a|⟨t,b,v⟩)
  · exact Or.inl a
  exact Or.inr ⟨t,b.trans_le l,v⟩

theorem cells_union (h : Test P) (X : Record) (k : ℕ) :
    (⋃ n, cells P X k n) = event P X k := by
  ext r
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨n,u⟩
    apply (h.1 k).up (x:=columns X (partialGraph r n)) _ u
    rintro _ (a|⟨t,_,v⟩)
    · exact Or.inl a
    exact Or.inr ⟨t,v⟩
  intro u
  obtain ⟨d,b,g⟩ := h.1 k (columns X (graph r)) u
  let f (i : ℕ) := i.unpair.2.unpair.1
  refine ⟨d.sup f+1,g _ ?_⟩
  intro i hi
  rcases b hi with a|⟨t,v⟩
  · exact Or.inl a
  exact Or.inr ⟨t,Nat.lt_succ_of_le (Finset.le_sup (f:=f) hi),v⟩

theorem cells_read (X : Record) (k n : ℕ) : Reads n (fun r => r ∈ cells P X k n) := by
  intro r s h
  have e : partialGraph r n = partialGraph s n := by
    ext i
    simp only [partialGraph,graph,Set.mem_ofPred_eq,tapeNat]
    exact and_congr_right fun l => by rw [h _ l]
  simp only [cells,Set.mem_ofPred_eq,e,imp_self]

theorem cells_mass (X : Record) (k n : ℕ) :
    fairHaar.real (cells P X k n) =
      (((Finset.range (2^n)).filter fun d => Nat.testBit d ∈ cells P X k n).card : ℝ) / 2^n := by
  have u := tile_mass n (fun r => r ∈ cells P X k n)
  have e : (tiles n (fun r => r ∈ cells P X k n)).carrier = cells P X k n :=
    Set.ext (tiles_mem (cells_read X k n))
  rw [e] at u
  unfold tiles at u
  rw [Finset.card_image_of_injOn] at u
  · exact u
  intro a ha b hb eq
  dsimp only at eq
  have t : Nat.testBit b ∈ rawCylinder (tapePrefix a.testBit n) := by
    rw [eq,rawCylinder_at]
    exact PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl)
  rw [rawCylinder_at] at t
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact (PiNat.mem_cylinder_iff.mp t i hi).symm
  have le := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((Finset.mem_range.mp (Finset.mem_filter.mp ha).1).trans_le le),
      Nat.testBit_lt_two_pow ((Finset.mem_range.mp (Finset.mem_filter.mp hb).1).trans_le le)]

theorem event_meas (h : Test P) (X : Record) (k : ℕ) : MeasurableSet (event P X k) := by
  rw [← cells_union h]
  apply MeasurableSet.iUnion
  intro n
  have e : (tiles n (fun r => r ∈ cells P X k n)).carrier = cells P X k n :=
    Set.ext (tiles_mem (cells_read X k n))
  rw [← e]
  exact (InvariantsUniversality.Chapter8.ClassHitTests.ClopenCode.carrier_clopen _).1.measurableSet

theorem mass_iff (h : Test P) (X : Record) (k a b : ℕ) :
    (a : ℝ) < b * fairHaar.real (event P X k) ↔
    ∃ n, a * 2^n < b * ((Finset.range (2^n)).filter fun d =>
      Nat.testBit d ∈ cells P X k n).card := by
  have eq (n : ℕ) : (a : ℝ) < b * fairHaar.real (cells P X k n) ↔
      a * 2^n < b * ((Finset.range (2^n)).filter fun d =>
        Nat.testBit d ∈ cells P X k n).card := by
    rw [cells_mass,← mul_div_assoc,lt_div_iff₀ (by positivity)]
    norm_cast
  simp_rw [← eq]
  rw [← cells_union h]
  constructor
  · intro lt
    have v := tendsto_measure_iUnion_atTop (μ:=fairHaar) (cells_mono h X k)
    have w := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp v
    exact ((w.const_mul (b : ℝ)).eventually (lt_mem_nhds lt)).exists
  rintro ⟨n,u⟩
  exact u.trans_le (mul_le_mul_of_nonneg_left
    (measureReal_mono (Set.subset_iUnion (cells P X k) n)) (by positivity))

theorem threshold_test (h : Test P) {a b : ℕ → ℕ} (ha : Num a) (hb : Num b) :
    Test (fun X i => (a i : ℝ) < b i * fairHaar.real (event P X i)) := by
  simp only [mass_iff h]
  apply test_ex
  apply count_test (P:=fun X p d => d.testBit ∈ cells P X p.unpair.1 p.unpair.2) _
    (fun _ => twoPow .right)
    (fun O => product ((ha O).comp .left) (twoPow .right)) (fun O => (hb O).comp .left)
  apply Operator.query (F:=fun Y => {k | P Y k})
    (P:=fun X p j => j ∈ columns X (partialGraph p.unpair.2.testBit p.unpair.1.unpair.2)) h
    (fun _ => projL .left)
  apply Test.or ((test_check fun _ => Check.eq (projL .right) (.const 0)).and
    (test_mem fun _ => projR .right))
  exact test_check fun _ =>
    (Check.eq (projL .right) (.const 1)).and
    ((Check.lt (projL (projR .right)) (projR (projL .left))).and
    (Check.eq (projR (projR .right)) (digit_r (projR .left) (projL (projR .right)))))

end
end RR.Mass
