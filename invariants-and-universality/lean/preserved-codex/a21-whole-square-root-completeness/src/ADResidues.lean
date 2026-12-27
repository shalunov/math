import ADCounters

/-! Delete at most three peripheral copies per word at each end
of the pairing. Count them without using any density hypothesis. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

variable {N l : ℕ}

def centralCopy (i : Fin (N*l)) := 1 ≤ i.modNat.val ∧ i.modNat.val+3 ≤ l

theorem edge_count (N l : ℕ) :
    (Finset.univ.filter fun i : Fin (N*l) => ¬ centralCopy i).card ≤ N*3 := by
  let f : Fin (N*l) → Fin N × Fin 3 := fun i =>
    (i.divNat, if i.modNat.val = 0 then 0 else if i.modNat.val+1 = l then 1 else 2)
  have hf : (Finset.univ.filter fun i : Fin (N*l) => ¬ centralCopy i).card ≤
      (Finset.univ : Finset (Fin N × Fin 3)).card := by
    apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
    intro i hi j hj he
    apply finProdFinEquiv.symm.injective
    have hd : i.divNat = j.divNat := congrArg Prod.fst he
    have hm : i.modNat = j.modNat := by
      apply Fin.ext
      have hz := congrArg Prod.snd he
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      unfold centralCopy at hi' hj'
      dsimp only [f] at hz
      split_ifs at hz <;> omega
    exact Prod.ext hd hm
  simpa using hf

variable {M : ℕ}
def overlap (M : ℕ) (K : ℤ) :=
  Finset.univ.filter (fun i : Fin M => 0 ≤ K-i.val ∧ K-i.val < M)

def reflectTick (K : ℤ) (i : Fin M) : Fin M :=
  if h : 0 ≤ K-i.val ∧ K-i.val < M then ⟨(K-i.val).toNat,by omega⟩ else i

theorem tick_sum {K : ℤ} {i : Fin M} (hi : i ∈ overlap M K) :
    (i.val:ℤ)+(reflectTick K i).val = K := by
  have h := (Finset.mem_filter.mp hi).2
  rw [reflectTick,dite_eq_left h]
  dsimp
  omega

theorem many_ticks {K : ℤ} (h₁ : (M:ℤ) ≤ 2*K+12) (h₂ : 2*K ≤ 3*(M:ℤ)+10) :
    M ≤ 2*(overlap M K).card+12 := by
  let f (i : Fin (min (K+1).toNat M - (K+1-M).toNat)) : Fin M :=
    ⟨(K+1-M).toNat+i.val,by have := i.isLt; omega⟩
  have h : (Finset.univ : Finset (Fin (min (K+1).toNat M - (K+1-M).toNat))).card ≤
      (overlap M K).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i _
      have := i.isLt
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      dsimp only [f]
      omega
    · intro i _ j _ he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  rw [Finset.card_univ,Fintype.card_fin] at h
  omega

end ToralAbC.Nested.Descent.Shift
