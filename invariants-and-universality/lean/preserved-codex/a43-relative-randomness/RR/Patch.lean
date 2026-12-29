import RR.Pick
open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open Set RR.Mass RR.Laws
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum RR.Cube
open scoped Classical
namespace RR.Fetch
noncomputable section

def pattern (n m : ℕ) (r : Tape) :=
  ∃ j < 2^n, j ∈ mask m ∧ ∀ i < n, Nat.testBit j i = r i

theorem pattern_read (n m : ℕ) : Reads n (pattern n m) := by
  rintro r s h ⟨j,a,b,u⟩
  exact ⟨j,a,b,fun i t => (u i t).trans (h i t)⟩

theorem pattern_bit (n m j : ℕ) (l : j < 2^n) :
    pattern n m j.testBit ↔ j ∈ mask m := by
  refine ⟨?_,fun h => ⟨j,l,h,fun _ _ => rfl⟩⟩
  rintro ⟨k,g,h,u⟩
  suffices k = j by rwa [← this]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases t : i < n
  · exact u i t
  have le := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_gt t)
  rw [Nat.testBit_lt_two_pow (l.trans_le le),Nat.testBit_lt_two_pow (g.trans_le le)]

def patch (d : ℕ) : Set Tape := (tiles d.unpair.1 (pattern d.unpair.1 d.unpair.2)).carrier

theorem clopen (d : ℕ) : IsClopen (patch d) := ClopenCode.carrier_clopen _

theorem patch_mass (n m : ℕ) :
    fairHaar.real (patch (Nat.pair n m)) = (size m (2^n) : ℝ) / 2^n := by
  simp only [patch,Nat.unpair_pair,tile_mass]
  unfold tiles
  rw [Finset.card_image_of_injOn]
  · unfold size
    rw [Finset.filter_congr (fun j hj => pattern_bit n m j (Finset.mem_range.mp hj))]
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

def req (P : Record → ℕ → Prop) (X : Record) (k j N d : ℕ) :=
  (j = 0 ∨ j * 2^d.unpair.1 < N * size d.unpair.2 (2^d.unpair.1)) ∧
  ∀ i ∈ mask d.unpair.2, Nat.testBit i ∈ cells P X k d.unpair.1

variable {P : Record → ℕ → Prop}

theorem req_sound (h : Test P) {X : Record} {k j N d : ℕ} (u : req P X k j N d) :
    patch d ⊆ event P X k ∧ (j:ℝ) ≤ N * fairHaar.real (patch d) := by
  obtain ⟨n,m,rfl⟩ : ∃ n m, d = Nat.pair n m := ⟨_,_,(Nat.pair_unpair _).symm⟩
  simp only [req,Nat.unpair_pair] at u
  constructor
  · intro r hr
    simp only [patch,Nat.unpair_pair,tiles_mem (pattern_read _ _)] at hr
    obtain ⟨i,_,g,t⟩ := hr
    rw [← cells_union h]
    exact Set.mem_iUnion.mpr ⟨n,cells_read X k n _ _ t (u.2 i g)⟩
  rcases u.1 with rfl|v
  · simp only [Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  rw [patch_mass,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast v.le

theorem req_complete (h : Test P) {X : Record} {k j N : ℕ}
    (u : j = 0 ∨ (j:ℝ) < N * fairHaar.real (event P X k)) : ∃ d, req P X k j N d := by
  rcases u with rfl|l
  · exact ⟨Nat.pair 0 0,by simp [req,mask]⟩
  obtain ⟨n,t⟩ := (mass_iff h X k j N).mp l
  obtain ⟨m,e⟩ := finite_mask ((Finset.range (2^n)).filter fun i =>
    Nat.testBit i ∈ cells P X k n)
  have z : size m (2^n) = ((Finset.range (2^n)).filter fun i =>
      Nat.testBit i ∈ cells P X k n).card := by
    unfold size
    congr 1
    exact Finset.filter_congr fun i hi => by simp [e,Finset.mem_range.mp hi]
  refine ⟨Nat.pair n m,?_⟩
  simp only [req,Nat.unpair_pair,z]
  refine ⟨Or.inr t,?_⟩
  intro i g
  rw [e] at g
  exact (Finset.mem_filter.mp g).2

end
end RR.Fetch
