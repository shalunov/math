import HeadBans

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

/-- The single tape contains all rows of the original model-coded array.
There is no enumeration chosen outside M. -/
theorem split_onto (e : Numbering A) : Surjective (splitReal e) := by
  intro s
  let B := N Z
  let P := B.prod B
  have n := Num.last B
  have i := e.code.comp (f:=Prod.snd) (V.snd P A.toBox)
  have same := i.eq (n.left.up A.toBox)
  have bit := ((n.right.up A.toBox).v).mem
    (s.coded.comp (r:=Prod.snd) (V.snd P A.toBox))
  let x := fun k : ℕ => decide (∃ a : I, e.num a = k.unpair.1 ∧ arr s a k.unpair.2 = true)
  have code : V B (fun _ => IU1082.real x) := by
    apply V.real (x:=fun _ => x)
    apply (D.some A.toBox (same.and bit)).congr
    intro t
    simp only [x,decide_eq_true_eq]
    exact exists_congr fun a => and_congr Iff.rfl (IU1082.mem_real _ _)
  let u : R M := ⟨x,code.memM 0⟩
  refine ⟨u,arr_inj ?_⟩
  rw [split_spec]
  funext a j
  change x (Nat.pair (e.num a) j) = arr s a j
  simp only [x,Nat.unpair_pair,e.inj.eq_iff,exists_eq_left]
  cases arr s a j <;> rfl

theorem total_response (e : Numbering A) (a : Samples A) (f : Output A hS)
    (cnt : CountableClasses Z S) (x : R M) :
    ∃ y : R M, ∀ z : R M,
      (∃ n : ℕ, ∀ j : ℕ, y.val (Nat.pair n j) = z.val j) ↔
      Quotient.mk S z = f (draw a (splitReal e x)) := by
  obtain ⟨u,hu⟩ := totalLists a f cnt (splitReal e x)
  obtain ⟨y,hy⟩ := split_onto (numIndex Z) u
  have rows := split_spec (numIndex Z) y
  rw [hy] at rows
  refine ⟨y,fun z => ?_⟩
  rw [← cell_iff z,← hu z]
  apply exists_congr
  intro n
  have h : (u n).val = fun j => y.val (Nat.pair n j) := congrFun rows n
  exact ⟨fun t => Subtype.ext (h.trans (funext t)),fun t j =>
    congrFun (h.symm.trans (congrArg Subtype.val t)) j⟩

theorem clopen_ban (d b : ℕ) : IsClopen {x | banned d b x} := by
  let l := b.unpair.1
  let F := (Finset.range (2^l)).filter (fun j => b.unpair.2.testBit (Nat.pair j 0))
  let C (j : ℕ) := PiNat.cylinder (word b j) (d+l)
  have eq : {x | banned d b x} = ⋃ j ∈ F, C j := by
    ext x
    simp only [banned,Set.mem_ofPred,Set.mem_iUnion,F,Finset.mem_filter,Finset.mem_range,C,
      PiNat.mem_cylinder_iff,exists_prop]
    exact exists_congr fun _ => and_assoc.symm
  rw [eq]
  apply isClopen_biUnion_finset
  intro j _
  refine ⟨?_,PiNat.isOpen_cylinder _ _ _⟩
  have e : C j = ⋂ i : ℕ, ⋂ (_ : i < d+l), {x : Tape | x i = word b j i} := by
    ext x
    simp only [C,PiNat.mem_cylinder_iff,mem_iInter,mem_ofPred]
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem budget_sum (b : ℕ) :
    (∑' n : ℕ, (4 : ℝ≥0∞)^(n+1) * ((2 : ℝ≥0∞)^(exponent b n))⁻¹) =
      ((2 : ℝ≥0∞)^b)⁻¹ := by
  have inv2 (k : ℕ) : ((2 : ℝ≥0∞)^k)⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,ENNReal.mul_inv (by simp) (by simp),ih,pow_succ]
  have h (n : ℕ) : (4 : ℝ≥0∞)^(n+1) * ((2 : ℝ≥0∞)^(exponent b n))⁻¹ =
      ((2 : ℝ≥0∞)^b)⁻¹ * ((2 : ℝ≥0∞)⁻¹ ^ n * 2⁻¹) := by
    have e : exponent b n = 2*(n+1) + (b+(n+1)) := by unfold exponent; omega
    rw [e,pow_add (2 : ℝ≥0∞) (2*(n+1)),pow_mul,show (2 : ℝ≥0∞)^2 = 4 by norm_num,
      ENNReal.mul_inv (by simp) (by simp),← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by finiteness),one_mul,
      pow_add (2 : ℝ≥0∞) b,ENNReal.mul_inv (by simp) (by simp),inv2 (n+1),pow_succ ((2 : ℝ≥0∞)⁻¹)]
  simp only [h,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric_two, ENNReal.mul_inv_cancel (by simp : (2:ℝ≥0∞) ≠ 0)
      (by simp : (2:ℝ≥0∞) ≠ ∞),mul_one]

/-- The two game instances supplied by internal AD for the very same
whole-class relation. This statement stops before strategy extraction. -/
theorem internal_games (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    (∀ x : R M, ∃ y : R M, ∀ z : R M,
      (∃ n : ℕ, ∀ j : ℕ, y.val (Nat.pair n j) = z.val j) ↔
      Quotient.mk S z = f (draw a (splitReal e x))) ∧
    (game e a f ∈ M ∧ (Wins M (game e a f) 0 ∨ Wins M (game e a f) 1)) ∧
    (∀ B ∈ M, ∀ b, ∃ W ∈ M,
      (∀ z, z ∈ W ↔ ∃ p : Moves Z, fairWin e a f B b p ∧ seqCode p.fn = z) ∧
      (Wins M W 0 ∨ Wins M W 1)) :=
  ⟨total_response e a f cnt,⟨game_code e a f,selectionGame ad e a f⟩,
    fun _ h b => fairGame ad e a f h b⟩

end InternalRHead
