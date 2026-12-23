module
public import MenuCutExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.MenuCut
variable {V : Type u}

section MixedScaleDemand

/-- The exact per-level budget in a mixed-scale packet forest. Levels
do not fall along a branch. For a fixed final level only starts below
it and the forward choices remaining below it enter the count. -/
theorem packet_level_budget (A : V → V → Prop) (level : V → Cardinal.{u})
    (Start : Set V) (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (hMono : ∀ {x y}, A x y → level x ≤ level y)
    (hStarts : Cardinal.mk {x : Start // level x.val ≤ b} ≤ b)
    (hLocal : ∀ x, level x ≤ b → Cardinal.mk {y | A x y ∧ level y ≤ b} ≤ b)
    (hReach : ∀ y, ∃ x ∈ Start, Relation.ReflTransGen A x y) :
    Cardinal.mk {y | level y ≤ b} ≤ b := by
  classical
  let U := {x : Start // level x.val ≤ b}
  let R (x y : V) : Prop := A x y ∧ level y ≤ b
  have hBound (x : U) : Cardinal.mk {y | Relation.ReflTransGen R x.val.val y} ≤ b := by
    let hNext (z : V) : Cardinal.mk {y | R z y} ≤ b := by
      by_cases h : level z ≤ b
      · exact hLocal z h
      · have he : {y | R z y} = ∅ := by
          exact Set.eq_empty_iff_forall_notMem.mpr (fun _ hy => h ((hMono hy.1).trans hy.2))
        rw [he]
        simp
    exact mk_forward_cone_le R x.val.val b hb hNext
  have hS : Cardinal.mk (Σ x : U, {y | Relation.ReflTransGen R x.val.val y}) ≤ b := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ (fun _ : U => b) hBound).trans (by
      rw [Cardinal.sum_const']
      exact (mul_le_mul' hStarts le_rfl).trans_eq (Cardinal.mul_eq_self hb))
  let read (p : Σ x : U, {y | Relation.ReflTransGen R x.val.val y}) : V := p.2.val
  have hSub : {y | level y ≤ b} ⊆ Set.range read := by
    rintro y hy
    obtain ⟨x,hx,h⟩ := hReach y
    have go {x y : V} (p : Relation.ReflTransGen A x y) (hy : level y ≤ b) :
        level x ≤ b ∧ Relation.ReflTransGen R x y := by
      induction p with
      | refl => exact ⟨hy,.refl⟩
      | tail _ hxy ih =>
        obtain ⟨hx,hr⟩ := ih ((hMono hxy).trans hy)
        exact ⟨hx,hr.tail ⟨hxy,hy⟩⟩
    obtain ⟨hx',hp⟩ := go h hy
    exact ⟨⟨⟨⟨x,hx⟩,hx'⟩,⟨y,hp⟩⟩,rfl⟩
  exact (Cardinal.mk_le_mk_of_subset hSub).trans (Cardinal.mk_range_le.trans hS)

theorem packet_demand_exact_level_le (A : V → V → Prop) (level : V → Cardinal.{u})
    (Start : Set V) (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (hMono : ∀ {x y}, A x y → level x ≤ level y)
    (hStarts : Cardinal.mk {x : Start // level x.val ≤ b} ≤ b)
    (hLocal : ∀ x, level x ≤ b → Cardinal.mk {y | A x y ∧ level y ≤ b} ≤ b)
    (hReach : ∀ y, ∃ x ∈ Start, Relation.ReflTransGen A x y) :
    Cardinal.mk {y | level y = b} ≤ b :=
  (Cardinal.mk_le_mk_of_subset (fun _ h => h.le)).trans
    (packet_level_budget A level Start b hb hMono hStarts hLocal hReach)

#print axioms packet_level_budget
#print axioms packet_demand_exact_level_le

end MixedScaleDemand

end IU.Root.BlockIncidence.MenuCut
