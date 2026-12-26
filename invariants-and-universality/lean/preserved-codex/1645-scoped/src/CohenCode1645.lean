import Cohen1645

/-! §16.4.5. Countable packing uses the actual Cohen real of each
colour. The injection preserves and reflects equality on every piece,
including for genuinely mixed colour names. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632 IU1637Cohen EastonGround EastonBV EastonBV.Name
universe u
variable {κ : Cardinal.{u}}

def cohenCode (x : Index (CohenBA κ) (Color κ)) (n : Color.{u} ℵ₀) : CohenBA κ :=
  ⨆ i, x.piece i ⊓ bit ℵ₀ (i,n)

private theorem restrictEq {B : Type u} [CompleteBooleanAlgebra B] {b c p q : B}
    (h : q ≤ p) (e : p ⊓ b = p ⊓ c) : q ⊓ b = q ⊓ c := by
  simpa only [← inf_assoc,inf_eq_left.mpr h] using congrArg (fun t => q ⊓ t) e

theorem cohenCode_piece (x : Index (CohenBA κ) (Color κ)) (i : Color κ) (n : Color.{u} ℵ₀)
    {p : CohenBA κ} (h : p ≤ x.piece i) :
    p ⊓ cohenCode x n = p ⊓ bit ℵ₀ (i,n) := by
  apply le_antisymm
  · unfold cohenCode
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    by_cases e : i = j
    · subst j
      exact inf_le_inf_left p inf_le_right
    · exact ((inf_le_inf h inf_le_left).trans (x.apart e).le_bot).trans bot_le
  · exact le_inf inf_le_left (le_iSup_of_le i (inf_le_inf h le_rfl))

private theorem sub_of_digits (i j : Color κ) (p : CohenBA κ)
    (he : ∀ n : Color.{u} ℵ₀, p ⊓ bit ℵ₀ (i,n) = p ⊓ bit ℵ₀ (j,n)) :
    p ≤ sub (cohenReal i) (cohenReal j) := by
  refine le_iInf fun n : Color.{u} ℵ₀ => le_himp_iff.mpr ?_
  change p ⊓ bit ℵ₀ (i,n) ≤ mem (check (ordLabel (ord.{u} ℵ₀) n)) (cohenReal j)
  rw [cohenReal,realMem,he n]
  exact inf_le_right

theorem cohenCode_iff (p : CohenBA κ) (x y : Index (CohenBA κ) (Color κ)) :
    p ≤ x.agree y ↔ ∀ n, p ⊓ cohenCode x n = p ⊓ cohenCode y n := by
  constructor
  · intro h n
    apply restrictEq h
    unfold Index.agree
    rw [iSup_inf_eq,iSup_inf_eq]
    exact iSup_congr fun i => (cohenCode_piece x i n inf_le_left).trans
      (cohenCode_piece y i n inf_le_right).symm
  · intro e
    have hs : p = ⨆ i, ⨆ j, (p ⊓ x.piece i) ⊓ y.piece j := by
      simp only [← inf_iSup_eq,Index.total,inf_top_eq]
    rw [hs]
    refine iSup_le fun i => iSup_le fun j => ?_
    by_cases hij : i = j
    · subst j
      exact le_iSup_of_le i (inf_le_inf inf_le_right le_rfl)
    let b := (p ⊓ x.piece i) ⊓ y.piece j
    have hd (n : Color.{u} ℵ₀) : b ⊓ bit ℵ₀ (i,n) = b ⊓ bit ℵ₀ (j,n) :=
      (cohenCode_piece x i n (p := b) (inf_le_left.trans inf_le_right)).symm.trans
        ((restrictEq (inf_le_left.trans inf_le_left) (e n)).trans
          (cohenCode_piece y j n inf_le_right))
    have h : b ≤ beq (cohenReal i) (cohenReal j) := by
      rw [beq_iff]
      exact le_inf (sub_of_digits i j b hd) (sub_of_digits j i b (fun n => (hd n).symm))
    exact (h.trans_eq (cohenDistinct i j hij)).trans bot_le

end IU1645
end

#print axioms IU1645.cohenCode_iff
