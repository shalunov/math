import DDGraph

/-! Center a short comparison at the orbit origin. The time window used
for the maximal estimate is proportional to the comparison length, even
when that length is a vanishing fraction of a parent cell. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

def sheltered (u : ℤ) (q M L : ℕ) :=
  u + (L+2:ℤ)*q ≤ 0 ∧ (L+2:ℤ)*q ≤ u+M*(q:ℤ)

variable {q M L : ℕ} {u v : ℤ}

theorem pivot_mem (hq : 0 < q) (hv : sheltered v q M L) (i : Fin M)
    (hl : q ≤ endAt u q i.val) (hr : endAt u q i.val < (L+2:ℤ)*q) :
    i ∈ overlap M (pivot q u v) := by
  have hp : 0 < (q:ℤ) := by omega
  have ht := Int.emod_add_ediv_mul (1-u-v) (q:ℤ)
  have := Int.emod_nonneg (1-u-v) hp.ne'
  have := Int.emod_lt_of_pos (1-u-v) hp
  unfold sheltered at hv
  unfold endAt at hl hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  unfold pivot
  constructor
  · by_contra! hn
    have h : (1-u-v)/q ≤ i.val := by omega
    have := mul_le_mul_of_nonneg_right h hp.le
    omega
  by_contra! hn
  have h : (M:ℤ)+i.val+1 ≤ (1-u-v)/q := by omega
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [add_mul,add_mul,one_mul] at hh
  omega

theorem origin_band (hq : 0 < q) (hu : sheltered u q M L) (hv : sheltered v q M L) :
    ∃ D : Finset (Fin M), L ≤ D.card ∧ D ⊆ overlap M (pivot q u v) ∧
      packedReads D (gridTime u q M) q 0 ((L+2)*q) := by
  let D := Finset.univ.filter fun i : Fin M =>
    q ≤ endAt u q i.val ∧ endAt u q i.val < (L+2:ℤ)*q
  have hh (i) (hi : i ∈ D) := (Finset.mem_filter.mp hi).2
  have hp : 0 < (q:ℤ) := by omega
  have hl : 0 ≤ -u := by
    have : 0 ≤ (L+2:ℤ)*q := by positivity
    exact neg_nonneg.mpr (by have := hu.1; omega)
  let s := (-u)/(q:ℤ)+1
  have h₀ : 0 ≤ s := by have := Int.ediv_nonneg hl hp.le; unfold s; omega
  have hz : 0 < u+s*q ∧ u+s*q ≤ q := by
    have := Int.emod_add_ediv_mul (-u) (q:ℤ)
    have := Int.emod_nonneg (-u) hp.ne'
    have := Int.emod_lt_of_pos (-u) hp
    unfold s
    rw [add_mul,one_mul]
    omega
  have hs : s + L ≤ M := by
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul]
    have he := hu.2
    rw [add_mul] at he
    omega
  refine ⟨D,?_,fun i hi => pivot_mem hq hv i (hh i hi).1 (hh i hi).2,?_,?_⟩
  · rw [← Fintype.card_fin L,← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun i : Fin L => (⟨s.toNat+i.val,by omega⟩ : Fin M))
    · intro i _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      dsimp only [endAt]
      have hi := mul_le_mul_of_nonneg_right (show (i.val:ℤ)+1 ≤ L by omega) hp.le
      have hn : 0 ≤ i.val*(q:ℤ) := by positivity
      rw [add_mul,one_mul] at hi
      rw [Nat.cast_add,Int.toNat_of_nonneg h₀,add_mul,add_mul (L:ℤ)]
      omega
    · intro i _ j _ he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  · intro i hi
    unfold gridTime
    rw [Nat.cast_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have := hh i hi
    omega
  have h := grid_disjoint hq (b:=(-u).toNat+1) (c:=(u+M*(q:ℤ)).toNat)
    (u:=u) D (by omega) (by omega)
  exact h.2

end ToralAbC.Nested.Descent.Shift.Paired
