import IU1637Interface

/-!
# Padding a request on one common probe set

The row embedding is chosen for all requested repetitions at once.
A single column embedding and a single probe-label name work for every row.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace IU1637
open Cardinal Order Set EastonGround IU1637Cohen

variable {P : Type u} [Preorder P] {ρ lam κ θ : Cardinal.{u}} {M : Type u}

/-- Pad the requested rectangle to a guest square. Choose a host and both
maps on one refinement, leaving the host row witness as a Boolean join. -/
theorem choose_request (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ) (W : Words P ρ θ)
    (H : M → Table P κ) (p : P) (hc : Covers lam p H)
    (T : Set (Carrier θ)) (hT : #T ≤ lam) :
    ∃ q ≤ p, ∃ m : M, ∃ G : Labels P ρ κ, ∀ y ∈ T, ∀ j : Carrier (succ ρ),
      condition q ≤ appears (W y j) (H m) G := by
  classical
  let I := ↥T × Carrier (succ ρ)
  have hi : #I ≤ #(Carrier lam) :=
    (request_card hρ h T hT).trans_eq (mk_ord_toType lam).symm
  have hr : #(Carrier ρ) ≤ #(Carrier lam) :=
    (mk_ord_toType ρ).trans_le (((lt_succ ρ).le.trans h.repeats).trans_eq
      (mk_ord_toType lam).symm)
  obtain ⟨row⟩ := (Cardinal.le_def _ _).mp hi
  obtain ⟨col⟩ := (Cardinal.le_def _ _).mp hr
  let entries (x : I × Carrier ρ) : PosetRO P := W x.1.1.val x.1.2 x.2
  let A : Table P lam := fun i j =>
    Function.extend (row.prodMap col) entries (fun _ => ⊥) (i, j)
  have padded (i : I) (r : Carrier ρ) : A (row i) (col r) = W i.1.val i.2 r :=
    (row.prodMap col).injective.extend_apply entries (fun _ => ⊥) (i, r)
  obtain ⟨p₁, h₁, m, hm⟩ := condition_choose (hc A)
  obtain ⟨p₂, h₂, F, hF⟩ := condition_choose hm
  obtain ⟨q, hq, D, hd⟩ := condition_choose hF
  let G : Labels P ρ κ :=
    ⟨fun r => D.cell (col r), fun r => D.total (col r), fun r => D.unique (col r)⟩
  refine ⟨q, hq.trans (h₂.trans h₁), m, G, ?_⟩
  intro y hy j
  let i : I := (⟨y, hy⟩, j)
  simp only [matchesTable, le_iInf_iff] at hd
  calc
    condition q = condition q ⊓ (⨆ k, F.cell (row i) k) := by rw [F.total, inf_top_eq]
    _ = ⨆ k, condition q ⊓ F.cell (row i) k := inf_iSup_eq _ _
    _ ≤ appears (W y j) (H m) G := by
      apply iSup_mono
      intro k
      apply le_iInf
      intro r
      apply LockedRows.partition_biimp _ _ (G.cell r) (H m k) (G.total r)
      intro l
      have e := le_himp_iff.mp (hd (row i) (col r) k l)
      rw [padded] at e
      rw [inf_assoc]
      exact e

end IU1637
