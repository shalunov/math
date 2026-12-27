import ADOccurs

/-! An input reader needs a copy on each side. On the output side
the beginning of the observed word need not be a copy boundary. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

variable {x : Tape Letter} {a z : ℤ} {w : List Letter} {r q : ℕ}

def short (C : Code Letter) (q : ℕ) := ∀ j ∈ C.sites, -(q:ℤ) ≤ j ∧ j ≤ q

theorem interior_copy {C : Code Letter} (hs : short C q) (hw : w.length = q)
    (h : occurs x a (repeatWord r w))
    (k : ℤ) (hz : z = a + k*q - 1)
    (hl : 2*q ≤ k*(q:ℤ)) (hr : k*q + q ≤ (r:ℤ)*q) : inside C x z w := by
  intro i hi j hj
  obtain ⟨hj₁,hj₂⟩ := hs j hj
  let t := j-1-i+k*q
  rw [show j+(z-i) = a+t by unfold t; omega]
  rw [exact_cyclic h (by unfold t; omega) (by rw [hw]; unfold t; omega)]
  unfold cyclic t
  rw [hw,Int.add_mul_emod_self_right]

theorem offset_phase {j : ℤ} (hq : 0 < q) {i : ℕ} (hi : i < q) :
    ((j+i) % (q:ℤ)).toNat = phase q (j%q).toNat i := by
  have h : 0 < (q:ℤ) := by omega
  have hp := Int.emod_nonneg j h.ne'
  have hs := Int.emod_lt_of_pos j h
  rw [← Int.emod_add_emod]
  unfold phase
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [← Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem interior_target (hq : 0 < q) (hw : w.length = q)
    (h : occurs x a (repeatWord r w))
    (hl : a ≤ -z) (hr : -z+q ≤ a+(r:ℤ)*q) : turns x z w := by
  let j := -z-a
  have hp : 0 < (q:ℤ) := by omega
  have h₁ := Int.emod_nonneg j hp.ne'
  have h₂ := Int.emod_lt_of_pos j hp
  unfold turns
  rw [hw]
  refine ⟨(j%q).toNat,by omega,?_⟩
  intro i hi
  have he := Int.emod_lt_of_pos (j+i) hp
  rw [← offset_phase (j:=j) hq hi,show -(z-i) = a+(j+i) by unfold j; omega,
    exact_cyclic h (by unfold j; omega) (by rw [hw]; unfold j; omega),cyclic,hw]
  rw [List.getElem?_eq_getElem (by omega),Option.getD_some]

end ToralAbC.Nested.Descent.Shift
