import CohenWords.Baire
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

open InvariantsUniversality.JPCube (exists_prefix)
def patch (a : Bin k) := {y | addr k y = a}
theorem patch_win (a : Bin k) : ∃ w, patch a = win w := by
  obtain ⟨m,_,p⟩ := Finset.mem_image.mp a.property
  have t : addr k m.testBit = a := Subtype.ext p
  exact ⟨Nat.pair k m,by unfold patch;rw [← t,bin_cyl,win_eq];simp only [Nat.unpair_pair]⟩

theorem patch_meas (a : Bin k) : MeasurableSet (patch a) := by
  obtain ⟨w,p⟩ := patch_win a
  rw [p]
  exact (win_open w).measurableSet

def lower (S : Set Tape) (k : ℕ) := {x | patch (addr k x) ⊆ S}
theorem lower_union (S : Set Tape) (k : ℕ) :
    lower S k = ⋃ a ∈ Finset.univ.filter (fun a : Bin k => patch a ⊆ S), patch a := by
  ext x
  simp only [mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨a,h,e⟩ => by
    change patch (addr k x) ⊆ S
    rw [show addr k x = a from e];exact h⟩

theorem lower_mono (S : Set Tape) : Monotone (lower S) := by
  intro i j h x v y q
  exact v ((addr_eq _ _ _).mpr fun a g => (addr_eq _ _ _).mp q a (g.trans_le h))

theorem inside (S : Set Tape) (k : ℕ) : lower S k ⊆ S := fun _ h => h rfl

theorem lower_exhaust {S : Set Tape} (o : IsOpen S) : ⋃ k, lower S k = S := by
  apply Subset.antisymm (iUnion_subset (inside S))
  intro x u
  obtain ⟨k,_,h⟩ := exists_prefix o u 0
  exact mem_iUnion.mpr ⟨k,fun _ t => h (PiNat.mem_cylinder_iff.mpr ((addr_eq _ _ _).mp t))⟩

theorem low_bound {S : Set Tape} (s : MeasurableSet S)
    (h : ∀ w, ¬ High L w (fun y => y ∈ S)) (U : Set Tape) (k : ℕ) :
    fairHaar (lower U k) ≤ 100 * fairHaar (U \ S) := by
  let J := Finset.univ.filter (fun a : Bin k => patch a ⊆ U)
  have t (a : Bin k) : fairHaar (patch a) ≤ 100 * fairHaar (patch a \ S) := by
    obtain ⟨w,p⟩ := patch_win a
    rw [p]
    exact le_of_not_gt (h w)
  have d : (↑J : Set (Bin k)).PairwiseDisjoint (fun a => patch a \ S) := by
    intro a _ b _ p
    exact Set.disjoint_left.mpr fun _ u v => p ((Eq.symm u.1).trans v.1)
  rw [lower_union]
  apply le_trans (measure_biUnion_finset_le J patch)
  apply le_trans (Finset.sum_le_sum fun a _ => t a)
  rw [← Finset.mul_sum,← measure_biUnion_finset d (fun a _ => (patch_meas a).diff s)]
  apply mul_le_mul_right
  apply measure_mono
  intro y g
  obtain ⟨a,b,u,v⟩ := mem_iUnion₂.mp g
  exact ⟨(Finset.mem_filter.mp b).2 u,v⟩

theorem measure_local {S : Set Tape} (s : MeasurableSet S)
    (h : ∀ w, ¬ High L w (fun y => y ∈ S)) : ∀ᵐ y ∂fairHaar, y ∉ S := by
  rw [ae_iff]
  simp only [not_not,show {x | x ∈ S} = S by rfl]
  by_contra z
  obtain ⟨U,b,o,_,d⟩ := s.exists_isOpen_sdiff_lt (μ:=fairHaar) (measure_ne_top _ _)
    (ε:=fairHaar S / 100) (ENNReal.div_ne_zero.mpr ⟨z,by norm_num⟩)
  have u : fairHaar U ≤ 100 * fairHaar (U \ S) := by
    conv_lhs => rw [← lower_exhaust o,(lower_mono _).directed_le.measure_iUnion]
    exact iSup_le (low_bound s h U)
  have t := (ENNReal.lt_div_iff_mul_lt (.inl (by norm_num : (100:ℝ≥0∞) ≠ 0))
    (.inl (by norm_num : (100:ℝ≥0∞) ≠ ⊤))).mp d
  rw [mul_comm] at t
  exact t.not_ge ((measure_mono b).trans u)

end CohenWords
