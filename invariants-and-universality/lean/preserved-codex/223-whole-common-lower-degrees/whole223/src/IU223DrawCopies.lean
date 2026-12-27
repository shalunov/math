import IU223TwoDraw
import RN223Copies

open IU16410 IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}} {I J p q i j : M.obj} {m n : N M}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

/-- Two actual countable arrays on separate copy slots have disjoint
degree ranges simultaneously, even with different parameters. -/
theorem disjoint_copies (ad : AD M) (hp : Emb M I p) (hq : Emb M J q)
    (ne : m ≠ n) (a b : M.obj) :
    Typical M M.omega (fun t => ∀ i, M.mem i I → ∀ j, M.mem j J →
      ¬TLe (X M a (copy M I p m t) i) (X M b (copy M J q n t) j) ∧
      ¬TLe (X M b (copy M J q n t) j) (X M a (copy M I p m t) i) ∧
      read M (draw M I a (copy M I p m t)) i ≠ read M (draw M J b (copy M J q n t)) j) := by
  apply simultaneous_of_ad ad (countable_omega M) (show CountableIn M I from ⟨p,hp⟩)
  · unfold X row; cp223
  intro i hi
  apply simultaneous_of_ad ad (countable_omega M) (show CountableIn M J from ⟨q,hq⟩)
  · unfold X row; cp223
  intro j hj
  have x := (into_copy hp m).2.1 _ hi
  have y := (into_copy hq n).2.1 _ hj
  have e : addr M p m i ≠ addr M q n j := fun h => ne (cp_inj (N.ext h)).1
  have u := two_draw_obstruction ad (countable_omega M) y x (Ne.symm e) (row M b j) (row M a i)
  have v := two_draw_obstruction ad (countable_omega M) x y e (row M a i) (row M b j)
  apply (typical_pair u v).imp
  intro t _ z
  rw [array_read (drawn _ _ _ _) hi,array_read (drawn _ _ _ _) hj]
  unfold X copy
  rw [sel_at (vaddr _ _ _) _ hi,sel_at (vaddr _ _ _) _ hj]
  exact ⟨z.1,z.2,fun h => z.1 ((degree_eq _ _).mp h).1⟩

/-- Even after arbitrary relabeling the two draws cannot have a
nonempty common subtuple. Both labels may depend on both draws. -/
theorem no_shared_position (ad : AD M) (hp : Emb M I p) (hq : Emb M J q)
    (ne : m ≠ n) (a b : M.obj) :
    Null M M.omega (fun t => ∃ i j, M.mem i I ∧ M.mem j J ∧
      read M (draw M I a (copy M I p m t)) i = read M (draw M J b (copy M J q n t)) j) := by
  apply Null.subset (disjoint_copies ad hp hq ne a b)
  rintro t _ ⟨i,j,hi,hj,h⟩ g
  exact (g i hi j hj).2.2 h

/-- A fixed degree vector cannot supply even one target position.
The fixed vector need not lie in the range of the draw map. -/
theorem no_fixed_position (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (a z : M.obj) :
    Null M I (fun r => ∃ i j, M.mem i I ∧ M.mem j J ∧
      read M (draw M I a r) i = read M z j) := by
  have t : Typical M I (fun r => ∀ i, M.mem i I → ∀ j, M.mem j J →
      read M (draw M I a r) i ≠ read M z j) := by
    apply simultaneous_of_ad ad c c
    · cp223
    intro i hi
    apply simultaneous_of_ad ad c q
    · cp223
    intro j _
    by_cases e : ∃ y : Real M, degree y = read M z j
    · obtain ⟨y,u⟩ := e
      apply (avoids_frozen_real hi (row M a i) y).imp
      intro r _ h k
      rw [array_read (drawn _ _ _ _) hi,← u] at k
      exact h ((degree_eq _ _).mp k).1
    exact typical_all fun r _ h => e ⟨_, (array_read (drawn _ _ _ _) hi).symm.trans h⟩
  apply Null.subset t
  rintro r _ ⟨i,j,hi,hj,h⟩ g
  exact g i hi j hj h

/-- No nonempty unmarked block can be matched with a fixed vector
under a principal auxiliary law, even by sample-dependent placements. -/
theorem no_unmarked_block (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (a z : M.obj) {U : M.obj} (sub : M.sub U I) (ne : ∃ i, M.mem i U) :
    ¬Positive M I (fun r => ∀ i, M.mem i U → ∃ j, M.mem j J ∧
      read M (draw M I a r) i = read M z j) := by
  obtain ⟨i,h⟩ := ne
  intro pos
  apply pos
  apply (no_fixed_position ad c q a z).subset
  intro r _ u
  obtain ⟨j,v,e⟩ := u i h
  exact ⟨i,j,sub _ h,v,e⟩

end IU223FO.Project
