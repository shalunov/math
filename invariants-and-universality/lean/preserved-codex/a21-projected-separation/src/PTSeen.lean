import SILabels

/-! Visibility at prefix length two in the original enumeration. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

open Branch
theorem node_one : node 1 = [0] := by
  rw [node, show (1:ℕ) = Nat.succ 0 from rfl, Encodable.decode_list_succ, Nat.unpair_zero]
  change ((List.cons <$> some (0:ℕ) <*> Encodable.decode (α := List ℕ) 0)).getD [] = _
  rw [list_decode_zero]
  rfl

variable (w : Word Bits 2)

theorem seen_only {r : ℕ} {u : List ℕ} (h : u ∈ Branch.seen w r) :
    r = 0 ∧ u = [0] := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  have hh := (Finset.mem_filter.mp hi).2.2
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with hz|ho
  · rw [hz, node_zero, List.length_nil] at hh
    omega
  · rw [ho, node_one, List.length_cons, List.length_nil] at hh
    have hr : r = 0 := by omega
    rw [hr, ho, node_one]
    exact ⟨rfl,rfl⟩

theorem high_zero (r : ℕ) (g : GroupAt w (r+1)) : g = 0 := by
  apply Subtype.ext
  apply Finsupp.support_eq_empty.mp
  exact Finset.eq_empty_iff_forall_notMem.mpr fun _ h =>
    Nat.succ_ne_zero r (seen_only w (g.property h)).1

theorem unit_vector (g : GroupAt w 0) (hg : g ≠ 0) :
    g.val = Finsupp.single [0] 1 := by
  have out (u : List ℕ) (h : u ≠ [0]) : g.val u = 0 :=
    Finsupp.notMem_support_iff.mp fun hu => h (seen_only w (g.property hu)).2
  have nz : g.val [0] ≠ 0 := by
    intro he
    apply hg
    apply Subtype.ext
    apply Finsupp.ext
    intro u
    change g.val u = 0
    by_cases hu : u = [0]
    · exact hu.symm ▸ he
    exact out u hu
  have h1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ nz
  apply Finsupp.ext
  intro u
  by_cases hu : u = [0]
  · subst u
    simpa using h1
  simp [out u hu, Ne.symm hu]

def shiftHom : GroupAt w 0 →+ Cube 1 where
  toFun := Branch.shift w 0
  map_zero' := Branch.shift_zero w 0
  map_add' := Branch.shift_add w 0

theorem observed_range : Saturation.observed w ≤ (shiftHom w).range := by
  unfold Saturation.observed
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨r,g,rfl⟩
  cases r with
  | zero => exact ⟨g,rfl⟩
  | succ r =>
    rw [high_zero w r g, Branch.shift_zero]
    exact zero_mem _

theorem odd_difference (z : Cube 1) (hz : z ∈ Saturation.observed w) (hn : z ≠ 0) :
    Branch.flip z = true := by
  obtain ⟨g,hg⟩ := observed_range w hz
  change Branch.shift w 0 g = z at hg
  subst z
  have h : g ≠ 0 := fun he => hn (he.symm ▸ Branch.shift_zero w 0)
  rw [Branch.flip_shift, Branch.odd, Branch.parity, unit_vector w g h]
  simp

theorem opposite (x y : Cube 1) (ho : Saturation.origin w x = Saturation.origin w y)
    (hn : x ≠ y) : Branch.flip x ≠ Branch.flip y := by
  have hm := Saturation.coset w y (x-y)
  rw [sub_add_cancel] at hm
  have hh := Branch.flip_add (x-y) y
  rw [sub_add_cancel, odd_difference w _ (hm.mp ho) (sub_ne_zero.mpr hn)] at hh
  rw [hh]
  cases Branch.flip y <;> decide
end ToralAbC.Symbolic.DepthTwo
