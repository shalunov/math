import PowerBounds1639

/-! §16.3.9. The larger powers have checked ground subsets as witnesses.
A forced equality between two named subsets must agree at every coordinate. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU1631 EastonBV EastonBV.Name
namespace IU1639
universe u
variable {B X I : Type u} [CompleteBooleanAlgebra B] {θ : Cardinal.{u}}

theorem subset_entry (a b : X → B) (x : X) :
    beq (asSet a) (asSet b) ⊓ a x ≤ b x := by
  have h := mem_congr_set (z := (check (IU1632.Raw.label x) : Name B))
    ((beq_iff (asSet a) (asSet b)).le.trans inf_le_left)
  change beq (asSet a) (asSet b) ⊓ coeff X (asSet a) x ≤ coeff X (asSet b) x at h
  rwa [asSet_read,asSet_read] at h

theorem checked_separate (B : Type u) [CompleteBooleanAlgebra B]
    (s t : Set X) (hne : s ≠ t) :
    beq (asSet (fun x => bit B (x ∈ s))) (asSet (fun x => bit B (x ∈ t))) = ⊥ := by
  by_contra hn
  apply hne
  ext x
  constructor
  · intro hx
    by_contra h
    have he := subset_entry (fun y => bit B (y ∈ s)) (fun y => bit B (y ∈ t)) x
    rw [bit_pos hx,bit_neg h,inf_top_eq] at he
    exact hn (bot_unique he)
  · intro hx
    by_contra h
    have he := subset_entry (fun y => bit B (y ∈ t)) (fun y => bit B (y ∈ s)) x
    rw [bit_pos hx,bit_neg h,inf_top_eq,beq_symm] at he
    exact hn (bot_unique he)

theorem old_power [Nontrivial B] (hu : ℵ₀ < θ) (hc : CCC B) (h : #(X → B) ≤ θ)
    (hg : 2 ^ #X = θ) : ExactPower B X θ :=
  exact_power hu hc h (fun s : Set X => fun x => bit B (x ∈ s))
    (mk_set.trans hg) (checked_separate B)

end IU1639
