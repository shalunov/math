import IU632TraceP

/-! An internal ternary word whose two-step repeats code an arbitrary real. -/
noncomputable section
namespace IU823FO.TraceP
open Classical
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 600000

private def letter (x : N M) := x = 0 ∨ x = 1 ∨ x = S 1

private def spare (x y : N M) : N M :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else S 1

private theorem spare_spec {x y : N M} (hx : letter x) (hy : letter y) :
    letter (spare x y) ∧ x ≠ spare x y ∧ y ≠ spare x y := by
  have t : S (1 : N M) ≠ 1 := (ne_of_lt (next _)).symm
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    simp [letter, spare, nz, nz.symm, sn, Ne.symm (sn _), t, t.symm]

/-- Start with 0,1. Reuse the older letter on a set bit and take the
remaining letter on a clear bit. -/
theorem markers (b : Real M) : ∃ p : Fn M, Inside p ∧
    (∀ i, p i = 0 ∨ p i = 1 ∨ p i = S 1) ∧ (∀ i, p i ≠ p (S i)) ∧
    ∀ i, M.mem i.v b.v ↔ p i = p (S (S i)) := by
  let g := fun i j : N M => cp (hi j)
    (if M.mem i.v b.v then lo j else spare (lo j) (hi j))
  have sg : Step g := by
    intro Γ A i j u v
    unfold g spare
    fd
  let q := iter (cp 0 1) g
  have hq : Inside q := by
    apply graph_exists
    exact Num.iter (s:=fun _ => g) (Num.const _) (Num.norm (V.root M))
      (sg (Num.norm (V.last _).up) (Num.norm (V.last _)))
  let p := fun i => lo (q i)
  have hp : Inside p := by
    unfold p
    rw [← hq.graph.fun_eq]
    apply graph_exists
    fd
  have shift (i) : p (S i) = hi (q i) := by
    unfold p q
    rw [iter_succ _ sg]
    exact lo_cp _ _
  have rule (i) : p (S (S i)) =
      if M.mem i.v b.v then p i else spare (p i) (p (S i)) := by
    rw [shift (S i), shift i]
    unfold p q
    rw [iter_succ _ sg]
    exact hi_cp _ _
  have inv (i) : letter (p i) ∧ letter (p (S i)) ∧ p i ≠ p (S i) := by
    apply D.ind (r:=fun j => letter (p j) ∧ letter (p (S j)) ∧ p j ≠ p (S j)) _ _ _ i
    · unfold letter
      rw [← hp.graph.fun_eq]
      fd
    · rw [shift]
      unfold p q
      rw [iter_zero _ sg, lo_cp, hi_cp]
      exact ⟨.inl rfl, .inr (.inl rfl), nz.symm⟩
    rintro j ⟨x, y, ne⟩
    rw [rule]
    split
    · exact ⟨y, x, ne.symm⟩
    · have h := spare_spec x y
      exact ⟨y, h.1, h.2.2⟩
  refine ⟨p, hp, fun i => (inv i).1, fun i => (inv i).2.2, fun i => ?_⟩
  rw [rule]
  split
  · exact iff_of_true (by assumption) rfl
  · exact iff_of_false (by assumption) (spare_spec (inv i).1 (inv i).2.1).2.1

end IU823FO.TraceP
