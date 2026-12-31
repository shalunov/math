import CohenWords.Without
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

def mass (q : ℕ) (H : I → Finset I) := ∏ i, rowWeight q (H i)
def rowRisk (q : ℕ) (P : (I → Finset I) → Prop) :=
  ∑ H, if P H then mass q H else 0

omit [DecidableEq I] in
theorem mass_nonneg (q : ℕ) (H : I → Finset I) : 0 ≤ mass q H := by
  apply Finset.prod_nonneg
  intro i _
  unfold rowWeight
  split <;> positivity

theorem mass_total {q : ℕ} (t : q ≤ Fintype.card I) :
    (∑ H : I → Finset I, mass q H) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun _ : I => rowWeight (I:=I) q)]
  simp_rw [row_total t]
  exact Finset.prod_const_one

omit [DecidableEq I] in
theorem supported {q : ℕ} {H : I → Finset I} (t : mass q H ≠ 0) (i : I) :
    (H i).card = q := by
  by_contra h
  exact t (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [rowWeight,h]))

theorem row_risk {q : ℕ} (t : q ≤ Fintype.card I) (s : I → Finset I) :
    rowRisk q (fun H => ∀ i, Disjoint (H i) (s i)) ≤
      (1-(q:ℝ)/Fintype.card I)^(∑ i, (s i).card) := by
  let P (i : I) (a : Finset I) := if Disjoint a (s i) then rowWeight q a else 0
  have b (H : I → Finset I) :
      (@ite ℝ (∀ i, Disjoint (H i) (s i)) (Classical.propDecidable _) (mass q H) 0) = ∏ i, P i (H i) := by
    split
    · rename_i h
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
    rename_i h
    obtain ⟨i,e⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [P,e])).symm
  unfold rowRisk
  simp_rw [b]
  rw [← Fintype.prod_sum P,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro a _
    unfold P
    rw [row_miss]
    positivity
  intro a _
  unfold P
  rw [row_miss,div_le_iff₀ (by exact_mod_cast Nat.choose_pos t),mul_comm]
  exact choose_drop _ _ _ t (Finset.card_le_univ _)

theorem avoid_pairs {N q : ℕ} (t : q ≤ Fintype.card I)
    (v s : Fin N → I) (h : Function.Injective (fun i => (v i,s i))) :
    rowRisk q (fun H => ∀ i, s i ∉ H (v i)) ≤ (1-(q:ℝ)/Fintype.card I)^N := by
  let E (a : I) := Finset.univ.filter (fun i => v i = a)
  let rows (a : I) := (E a).image s
  have f (a : I) : (rows a).card = (E a).card := by
    apply Finset.card_image_of_injOn
    intro i u j l e
    exact h (Prod.ext ((Finset.mem_filter.mp u).2.trans (Finset.mem_filter.mp l).2.symm) e)
  have e : (∑ a, (rows a).card) = N := by
    simp_rw [f,E]
    rw [Finset.sum_card_fiberwise_eq_card_filter _ _ v]
    simp
  have p : (fun H : I → Finset I => ∀ i, s i ∉ H (v i)) = (fun H => ∀ i, Disjoint (H i) (rows i)) := by
    funext H
    apply propext
    constructor
    · intro k i
      apply Finset.disjoint_left.mpr
      intro j y u
      obtain ⟨b,d,rfl⟩ := Finset.mem_image.mp u
      rw [← (Finset.mem_filter.mp d).2] at y
      exact k b y
    intro g i l
    exact Finset.disjoint_left.mp (g (v i)) l
      (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩)
  rw [p]
  exact (row_risk t rows).trans_eq (by rw [e])

def slots (k n d : ℕ) := 2^(k-(d+n+2))
theorem slots_cost {n d : ℕ} (t : d+n+2 ≤ k) : slots k n d * 2^(d+n+2) = 2^k := by
  rw [slots,← pow_add,Nat.sub_add_cancel t]
theorem slots_le (k n d : ℕ) : slots k n d ≤ Fintype.card (Bin k) := by
  rw [addr_card]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem avoid_realized {N n d : ℕ} (t : d+n+2 ≤ k)
    (v s : Fin N → Tape) (h : Function.Injective (fun i => pairCell k (v i) (s i))) :
    rowRisk (slots k n d) (fun H => ∀ i, addr k (s i) ∉ H (addr k (v i))) ≤
      (1-1/(2:ℝ)^(d+n+2))^N := by
  have inj : Function.Injective (fun i => (addr k (v i),addr k (s i))) := by
    intro a b e
    exact h (Nat.pair_eq_pair.mpr
      ⟨congrArg Subtype.val (congrArg Prod.fst e),congrArg Subtype.val (congrArg Prod.snd e)⟩)
  have q := avoid_pairs (slots_le k n d) (fun i => addr k (v i)) (fun i => addr k (s i)) inj
  rw [addr_card,Nat.cast_pow,Nat.cast_ofNat,
    show (slots k n d:ℝ) / 2^k = 1/(2:ℝ)^(d+n+2) by
      rw [div_eq_div_iff (by positivity) (by positivity),one_mul];exact_mod_cast slots_cost t] at q
  exact q

end CohenWords
