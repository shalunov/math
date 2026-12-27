import P223Projection

open IU16410 IU222FO IU221FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}} {I J i j a b : M.obj}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

/-- Avoid a fixed real even with the parameter joined into the sampled row. -/
theorem avoids_frozen_real (hi : M.mem i I) (x y : Real M) :
    Typical M I (fun r => ¬TLe (join x (row M r i)) y) := by
  apply (frozen_diffuse hi x (single_fin M (degree y)) (single_degree ⟨y,rfl⟩)).subset
  intro r _ h
  exact ⟨y,single_mem.mpr rfl,not_not.mp h⟩

/-- Ordered pair of different target sites, with their actual parameters.
The second site almost surely does not lie below the first. -/
theorem two_draw_obstruction (ad : AD M) (c : CountableIn M I)
    (hi : M.mem i I) (hj : M.mem j I) (ne : i ≠ j) (x y : Real M) :
    Typical M I (fun r => ¬TLe (join y (row M r j)) (join x (row M r i))) := by
  have d : Event₂ M (fun u v => ¬TLe (join y v) (join x u)) :=
    fun p q => (D.TLe ((RV.const y).join q) ((RV.const x).join p)).neg
  apply (two_independent_reals (P:=fun u v => ¬TLe (join y v) (join x u)) ad c hi hj ne d).mpr
  exact typical_all fun t _ => avoids_frozen_real (single_mem.mpr rfl) y (join x (row M t i))

/-- Same assertion in the actual one-tape realization. -/
theorem two_stripe_obstruction (ad : AD M) {m n : N M} (ne : m ≠ n) (x y : Real M) :
    Dyadic.Vanishes (fun z => TLe (join y (stripe z n)) (join x (stripe z m))) := by
  have d : Event₂ M (fun u v => ¬TLe (join y v) (join x u)) :=
    fun p q => (D.TLe ((RV.const y).join q) ((RV.const x).join p)).neg
  have h := (independent_stripes (P:=fun u v => ¬TLe (join y v) (join x u)) ad ne d).mpr (typical_all fun t _ =>
    avoids_frozen_real (single_mem.mpr rfl) y (join x (row M t m.v)))
  simpa only [not_not] using h

/-- Every pair at once, including the nonstandard indices of the model.
This prevents any two different positions of an unordered target block
from representing the same degree. -/
theorem all_draws_incomparable (ad : AD M) (c : CountableIn M I) (a : M.obj) :
    Typical M I (fun r => ∀ i, M.mem i I → ∀ j, M.mem j I → i ≠ j →
      ¬TLe (X M a r j) (X M a r i) ∧ ¬TLe (X M a r i) (X M a r j) ∧
      read M (draw M I a r) i ≠ read M (draw M I a r) j) := by
  apply simultaneous_of_ad ad c c
  · unfold X row; fc
  intro i hi
  apply simultaneous_of_ad ad c c
  · unfold X row; fc
  intro j hj
  by_cases e : i = j
  · exact typical_all fun _ _ h => (h e).elim
  have h := two_draw_obstruction ad c hi hj e (row M a i) (row M a j)
  have k := two_draw_obstruction ad c hj hi (Ne.symm e) (row M a j) (row M a i)
  apply (typical_pair h k).imp
  intro r _ z _
  refine ⟨z.1,z.2,?_⟩
  rw [array_read (drawn _ _ _ _) hi,array_read (drawn _ _ _ _) hj]
  exact fun eq => z.2 ((degree_eq _ _).mp eq).1

/-- The second array avoids the entire first array, including all its
lower degrees. This holds for each fixed first array and hence also
for two independent copies with unrelated parameters and index sets. -/
theorem against_frozen_draw (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (a b t : M.obj) :
    Typical M I (fun r => ∀ i, M.mem i I → ∀ j, M.mem j J →
      ¬TLe (X M a r i) (X M b t j) ∧
      read M (draw M I a r) i ≠ read M (draw M J b t) j) := by
  apply simultaneous_of_ad ad c c
  · unfold X row; fc
  intro i hi
  apply simultaneous_of_ad ad c q
  · unfold X row; fc
  intro j hj
  apply (avoids_frozen_real hi (row M a i) (X M b t j)).imp
  intro r _ v
  refine ⟨v,?_⟩
  rw [array_read (drawn _ _ _ _) hi,array_read (drawn _ _ _ _) hj]
  exact fun eq => v ((degree_eq _ _).mp eq).1

end IU223FO.Project
