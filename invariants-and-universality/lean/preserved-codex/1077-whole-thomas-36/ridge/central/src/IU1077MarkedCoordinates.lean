import IU1077PowerRecord
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

open scoped commutatorElement
variable (D : Ledger L)
theorem base_mono {M : Stage} {C : Ledger M} (k : D.K ≤ C.K) : L.N ≤ M.N := by
  intro x hx
  obtain ⟨z,hz⟩ := (D.domain x).mp hx
  exact (C.domain x).mpr ⟨z,k hz⟩

include h
theorem rich_derived :
    Infinite ((_root_.commutator Seed).map L.π) ∧
      ¬ IsCyclic ((_root_.commutator Seed).map L.π) := by
  have e : (_root_.commutator Seed).map L.π = _root_.commutator L.Q := by
    unfold _root_.commutator
    rw [Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
  rw [e]
  apply normal_size h
  intro k
  have := h.infinite
  obtain ⟨x,hx⟩ := exists_ne (1 : L.Q)
  apply h.conjugates x hx
  apply (finite_singleton x).subset
  rintro _ ⟨g,rfl⟩
  have c : ⁅g,x⁆ ∈ _root_.commutator L.Q :=
    commutator_mem_commutator (mem_top _) (mem_top _)
  rw [k,mem_bot,commutatorElement_eq_one_iff_mul_comm] at c
  change g*x*g⁻¹ = x
  rw [c,mul_inv_cancel_right]

theorem tag_coordinate (z : FreeCentre) (R : ℕ) :
    ∃ M : Stage, ∃ C : Ledger M, D.K ≤ C.K ∧ Eligible M ∧ keeps L M (seedWords.ball R) ∧
       ∃ y ∈ _root_.commutator Seed, (y,z) ∈ C.K := by
  obtain ⟨a,b⟩ := rich_derived h
  obtain ⟨M,C,k,e,r,y,u,v⟩ := mixed_record h D a b 1 z R
  rw [mul_one] at v
  exact ⟨M,C,k,e,r,y,u,v⟩

end
end IU1077.Cap.Filling
