import TreeLanguage

/-! Independent sibling bijections at each source vertex extend to a rooted
tree isomorphism. The inverse recovers the source parent before decoding
the last step. -/

namespace SingleRows
variable {I : Type} (d : Trail I → I → ((ℕ × ℕ) ≃ (ℕ × ℕ)))

private def forwardTrail : Trail I → Trail I
  | [] => []
  | (i,p) :: s => (i,d s i p) :: forwardTrail s

private def backwardTrail : Trail I → Trail I
  | [] => []
  | (i,p) :: s =>
    let t := backwardTrail s
    (i,(d t i).symm p) :: t

def trailMap : Trail I ≃ Trail I where
  toFun := forwardTrail d
  invFun := backwardTrail d
  left_inv s := by
    induction s with
    | nil => rfl
    | cons q s ih =>
      obtain ⟨i,p⟩ := q
      simp only [forwardTrail, backwardTrail, ih, Equiv.symm_apply_apply]
  right_inv s := by
    induction s with
    | nil => rfl
    | cons q s ih =>
      obtain ⟨i,p⟩ := q
      simp only [backwardTrail, forwardTrail, ih, Equiv.apply_symm_apply]

theorem trail_nil : trailMap d [] = [] := rfl

theorem trail_cons (s : Trail I) (i : I) (p : ℕ × ℕ) :
    trailMap d ((i,p) :: s) = (i,d s i p) :: trailMap d s := rfl

theorem trail_edge (i : I) (s t : Trail I) :
    Edge i s t ↔ Edge i (trailMap d s) (trailMap d t) := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,trail_cons d s i p⟩
  · rintro ⟨p,h⟩
    refine ⟨(d s i).symm p,(trailMap d).injective ?_⟩
    rw [trail_cons, Equiv.apply_symm_apply, h]

end SingleRows
