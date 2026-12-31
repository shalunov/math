import CohenWords.Targets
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

def wordCodes (k : ℕ) := (Finset.range (2^k)).image (fun a => cell k a.testBit)
abbrev Bin (k : ℕ) := ↥(wordCodes k)
def addr (k : ℕ) (x : Tape) : Bin k :=
  ⟨cell k x,by
    obtain ⟨a,u,g⟩ := bit_cover x k
    exact Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr u,by unfold cell;rw [prefix_eq g]⟩⟩

theorem addr_eq (x y : Tape) (k : ℕ) :
    addr k x = addr k y ↔ ∀ i < k, x i = y i := by
  constructor
  · intro t i h
    exact cell_reads (congrArg Subtype.val t) h
  exact fun u => Subtype.ext (congrArg encode (prefix_eq u))

theorem bin_cyl (x : Tape) (k : ℕ) :
    {y | addr k y = addr k x} = rawCylinder (tapePrefix x k) := by
  rw [rawCylinder_at]
  ext y
  exact (addr_eq y x k).trans PiNat.mem_cylinder_iff.symm

theorem bin_mass (a : Bin k) : fairHaar.real {y | addr k y = a} = ((2:ℝ)^k)⁻¹ := by
  obtain ⟨i,_,g⟩ := Finset.mem_image.mp a.property
  have d : addr k i.testBit = a := Subtype.ext g
  rw [← d,bin_cyl,word_mass,prefix_length]

theorem bins_bound (H : Finset (Bin k)) :
    fairHaar.real {y | addr k y ∈ H} ≤ (H.card:ℝ) / 2^k := by
  rw [show {y | addr k y ∈ H} = ⋃ a ∈ H, {y | addr k y = a} from by ext; simp]
  refine (measureReal_biUnion_finset_le H _).trans_eq ?_
  simp [bin_mass,div_eq_mul_inv]

/-- All finite binary tests in the lottery have genuine numerical table
codes, with no restriction on which subset of bins was selected. -/
theorem table_words (k : ℕ) (H : Bin k → Bool) :
    ∃ j : ℕ, ∀ n d, lock (key n d j) = k ∧
      ∀ y, tagWord (key n d j) y ↔ H (addr k y) = true := by
  let S := (Finset.univ.filter (fun a => H a = true)).image Subtype.val
  obtain ⟨b,t⟩ := finite_mask S
  refine ⟨Nat.pair k b,fun n d => ⟨by simp [lock,key],fun y => ?_⟩⟩
  simp only [tagWord,key,bins,lock,Nat.unpair_pair]
  change cell k y ∈ mask b ↔ _
  rw [t,Finset.mem_coe]
  constructor
  · intro q
    obtain ⟨a,h,e⟩ := Finset.mem_image.mp q
    have u : a = addr k y := Subtype.ext e
    rw [← u]
    exact (Finset.mem_filter.mp h).2
  intro q
  exact Finset.mem_image.mpr ⟨addr k y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩,rfl⟩

theorem table_pairs (k : ℕ) (H : Bin k → Finset (Bin k)) :
    ∃ j : ℕ, ∀ n d, lock (key n d j) = k ∧
      ∀ x y, tagPair (key n d j) x y ↔ addr k y ∈ H (addr k x) := by
  let T (a : Bin k) := (H a).image (fun z => Nat.pair a.val z.val)
  let S := Finset.univ.biUnion T
  obtain ⟨b,t⟩ := finite_mask S
  refine ⟨Nat.pair k b,fun n d => ⟨by simp [lock,key],fun x y => ?_⟩⟩
  simp only [tagPair,key,bins,lock,Nat.unpair_pair]
  change Nat.pair (cell k x) (cell k y) ∈ mask b ↔ _
  rw [t,Finset.mem_coe]
  constructor
  · intro q
    obtain ⟨a,_,e⟩ := Finset.mem_biUnion.mp q
    obtain ⟨c,h,v⟩ := Finset.mem_image.mp e
    obtain ⟨g,s⟩ := Nat.pair_eq_pair.mp v
    rwa [← (Subtype.ext g : a = addr k x),← (Subtype.ext s : c = addr k y)]
  intro p
  exact Finset.mem_biUnion.mpr ⟨addr k x,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨addr k y,p,rfl⟩⟩

theorem category_rows (k n d r e f : ℕ) (A : Tape) (H : Bin k → Finset (Bin k))
    (u : ∀ a, (H a).card * 2^(d+n+2) ≤ 2^k) :
    ∃ j, ∀ X V S, run e (data X) = data V → run f (data X) = data S →
      (forward C A r e f X (key n d j) ↔ addr k S ∈ H (addr k V)) := by
  obtain ⟨j,h⟩ := table_pairs k H
  refine ⟨j,fun x v s p q => ?_⟩
  rw [cat_table p q,(h n d).2]
  refine and_iff_left ?_
  simp_rw [(h n d).2]
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (by unfold credit fairTestBudget;finiteness),credit_real,← measureReal_def]
  apply (bins_bound _).trans
  simp only [depth,key,Nat.unpair_pair]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast u _

end CohenWords
