import Native

open Part
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

open ActualTotalRecursiveIn

theorem native_finite_numeric_table {O : Set (ℕ → Part ℕ)} (N : ℕ) (F : ℕ → ℕ)
    (hz : ∀ i, N ≤ i → F i = 0) : ActualTotalRecursiveIn O F := by
  induction N generalizing F with
  | zero =>
    apply nativeRecursiveIn_pointwise_eq (zero (O := O))
    intro i
    exact congrArg Part.some (hz i (Nat.zero_le _)).symm
  | succ n ih =>
    let G := fun i => if i = n then 0 else F i
    have hG : ActualTotalRecursiveIn O G := ih G fun i hi => by
      by_cases he : i = n
      · simp [G,he]
      · simp [G,he,hz i (by omega)]
    apply nativeRecursiveIn_pointwise_eq (branchEqConst n id (const (F n)) hG)
    intro i
    by_cases h : i = n <;> simp [h,G]

def finiteActualOracleDeck {n : ℕ} (F : Fin n → ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : a.unpair.1 < n then F ⟨a.unpair.1,h⟩ a.unpair.2 else 0

theorem finiteActualOracleDeck_native {O : Set (ℕ → Part ℕ)} {n : ℕ}
    (F : Fin n → ℕ → ℕ) (hF : ∀ i, ActualTotalRecursiveIn O (F i)) :
    ActualTotalRecursiveIn O (finiteActualOracleDeck F) := by
  induction n with
  | zero =>
    apply nativeRecursiveIn_pointwise_eq (zero (O := O))
    intro a
    simp [finiteActualOracleDeck]
  | succ n ih =>
    have tail := ih (fun i => F i.castSucc) (fun i => hF i.castSucc)
    apply nativeRecursiveIn_pointwise_eq (branchEqConst n left (comp (hF (Fin.last n)) right) tail)
    intro a
    change Part.some (if a.unpair.1 = n then F (Fin.last n) a.unpair.2 else
      finiteActualOracleDeck (fun i => F i.castSucc) a) = Part.some (finiteActualOracleDeck F a)
    by_cases he : a.unpair.1 = n
    · simp [finiteActualOracleDeck,he,Fin.last]
    by_cases h : a.unpair.1 < n
    · simp [finiteActualOracleDeck,he,h,Nat.lt_succ_of_lt h]
    · have hh : ¬ a.unpair.1 < n+1 := by omega
      simp [finiteActualOracleDeck,he,h,hh]

end InvariantsUniversality.SmoothFiber9416.JumpCode
