import SWRecover

/-! Count distinct realized observations above a fixed coarser observation.
The prefix-fiber calculation is the original one from GRFiber. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

variable {X Y Z : Type} {b d t u : ℕ}

abbrev Refinements (f : X → Y) (g : X → Z) (x : X) :=
  {z : Z // ∃ y, f y = f x ∧ g y = z}

def observedFiber (R : Roster X b d) (h : t ≤ u) (k : u ≤ d)
    (f : X → Y) (g : X → Z)
    (hf : ∀ x y, f x = f y ↔ R.project (h.trans k) x = R.project (h.trans k) y)
    (hg : ∀ x y, g x = g y ↔ R.project k x = R.project k y) (x : X) :
    Refinements f g x ≃ R.Fiber h k (R.project (h.trans k) x) := by
  let lookup (z : Refinements f g x) : R.Fiber h k (R.project (h.trans k) x) :=
    ⟨R.project k z.property.choose, (R.truncate_project h k _).trans
      ((hf _ _).mp z.property.choose_spec.1)⟩
  apply Equiv.ofBijective lookup
  constructor
  · intro z z' he
    apply Subtype.ext
    exact z.property.choose_spec.2.symm.trans (((hg _ _).mpr
      (congrArg Subtype.val he)).trans z'.property.choose_spec.2)
  · rintro ⟨q,hq⟩
    obtain ⟨y,hy⟩ := Quotient.exists_rep q
    have ey : f y = f x := (hf _ _).mpr (by
      rw [← R.truncate_project h k y]
      exact (congrArg (R.truncate h k) hy).trans hq)
    let z : Refinements f g x := ⟨g y,y,ey,rfl⟩
    exact ⟨z,Subtype.ext (((hg z.property.choose y).mp z.property.choose_spec.2).trans hy)⟩

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

variable (w : Word Bits (n+1))

theorem inherited_rows (ht : t ≤ S.r) (j : S.Row) :
    Nat.card {k : S.Row // S.projected w (ht.trans (Nat.le_succ S.r)) k =
      S.projected w (ht.trans (Nat.le_succ S.r)) j} = S.B^(S.u+1-t) := by
  simp only [S.inherited_product w ht]
  exact S.nextRows.row_count _ _

theorem center_rows (j : S.Row) :
    Nat.card {k : S.Row // S.centralEq w k j} = S.B^(S.u-S.r) := by
  simp only [S.center_prefix]
  rw [S.nextRows.row_count,Nat.succ_sub_succ_eq_sub]

theorem birth_rows (hu : S.u = S.r+1) (j : S.Row) :
    Nat.card {k : S.Row // S.centralEq w k j} = S.B := by
  rw [S.center_rows,show S.u-S.r = 1 by omega,pow_one]

theorem inherited_fibers (h : t ≤ u) (hu : u ≤ S.r) (j : S.Row) :
    Nat.card (Refinements
      (S.projected w ((h.trans hu).trans (Nat.le_succ S.r)))
      (S.projected w (hu.trans (Nat.le_succ S.r))) j) = S.B^(u-t) := by
  let k := (hu.trans (Nat.le_succ S.r)).trans S.wide
  exact (Nat.card_congr (observedFiber S.nextRows h k _ _
    (S.inherited_product w (h.trans hu)) (S.inherited_product w hu) j)).trans
      (S.nextRows.fiber_card h k _)

theorem center_fibers (j : S.Row) :
    Nat.card (Refinements (S.projected w (Nat.le_succ S.r)) (S.centerList w) j) = S.B := by
  have hg (x y : S.Row) := (S.center_list_eq w x y).trans (S.center_prefix w x y)
  exact (Nat.card_congr (observedFiber S.nextRows (Nat.le_succ S.r) S.wide _ _
    (S.inherited_product w le_rfl) hg j)).trans (S.nextRows.adjacent_card S.wide _)

end Stage
end ToralAbC.Nested.Scheduled
