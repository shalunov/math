import IUA41Statement
import IUA41Cut
import IU1073Cone

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


variable {F G : Cantor → Cantor} {c : Cantor}

def AboveAt (F : Cantor → Cantor) (c : Cantor) : Prop :=
  ∀ x, ActualTuringLe c x → ActualTuringLe x (F x)

theorem over_borel {Z : Type} [MeasurableSpace Z] (fm : Measurable F)
    {y t : Z → Cantor} (my : Measurable y) (mt : Measurable t) :
    MeasurableSet {z | Over F c (y z) (t z)} :=
  (reduce_borel measurable_const mt).inter (degree_borel (fm.comp mt) my)

theorem eligible_borel (fm : Measurable F) : MeasurableSet (eligible F c) :=
  (reduce_borel measurable_const measurable_fst).inter
    (over_borel fm (fm.comp measurable_fst) measurable_snd)

theorem fiber_same {y y' : Cantor} (e : actualDegree y = actualDegree y') :
    fiber F G c y = fiber F G c y' := by
  unfold fiber Over
  rw [e]

def reached (F : Cantor → Cantor) (c : Cantor) : Set Cantor :=
  {y | ∃ t, Over F c y t}

theorem reaches (hf : AboveAt F c) (y : Cantor) :
    y ∈ reached F c ↔ ∃ i, Over F c y (candidate i y) := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨i,e⟩ := candidate_covers ((hf t ht.1).trans (eq_le ht.2))
    exact ⟨i,e.symm ▸ ht⟩
  exact fun ⟨_,h⟩ => ⟨_,h⟩

theorem reached_borel (fm : Measurable F) (hf : AboveAt F c) :
    MeasurableSet (reached F c) := by
  rw [show reached F c = {y | ∃ i, Over F c y (candidate i y)} from Set.ext (reaches hf),
    ofPred_exists]
  exact MeasurableSet.iUnion fun i => over_borel fm measurable_id (candidate_measurable i)

/-- A real-valued Borel right inverse in degree. It has no invariance
requirement and need not be computed from its input. -/
theorem right_inverse (fm : Measurable F) (hf : AboveAt F c) :
    ∃ r : Cantor → Cantor, Measurable r ∧ ∀ y ∈ reached F c, Over F c y (r y) := by
  obtain ⟨k,mk,hk⟩ := scan (fun y i => Over F c y (candidate i y))
    (fun i => over_borel fm measurable_id (candidate_measurable i))
  have m : Measurable (fun p : Cantor × ℕ => candidate p.2 p.1) :=
    measurable_from_prod_countable_left candidate_measurable
  exact ⟨fun y => candidate (k y) y, m.comp (measurable_id.prodMk mk),
    fun y hy => hk y ((reaches hf y).mp hy)⟩

theorem range_cone (fm : Measurable F) (hf : AboveAt F c) : OnCone (· ∈ reached F c) := by
  have inv (x y : Cantor) (h : actualTapeDegreeSame x y) :
      x ∈ reached F c ↔ y ∈ reached F c := by
    change (∃ t, Over F c x t) ↔ ∃ t, Over F c y t
    unfold Over
    rw [same.mpr h]
  rcases borel_cone_dichotomy_1073 _ (reached_borel fm hf) inv with h | ⟨b,h⟩
  · exact h
  · have hi := hf (pair c b) (pairL _ _)
    exact (h _ ((pairR _ _).trans hi) ⟨pair c b,pairL _ _,rfl⟩).elim

theorem count_inverse (hg : AboveAt G c) (F : Cantor → Cantor) (d : Degree) :
    {y | d ∈ fiber F G c y}.Countable := by
  obtain ⟨r,rfl⟩ := actualDegree_surjective d
  let U (t : Cantor) := actualDegree ⁻¹' {actualDegree (F t)}
  have hu : (⋃ t ∈ {t | ActualTuringLe t r}, U t).Countable :=
    (lowerTapes_countable r).biUnion fun _ _ => actualDegree_fibres_countable _
  apply hu.mono
  rintro y ⟨t,ht,eq⟩
  exact mem_iUnion₂.mpr ⟨t,(hg _ ht.1).trans (eq_le eq),ht.2.symm⟩

/-- First cone use, on the invariant Borel comparison set. -/
theorem failure (f : BorelLift F) (g : BorelLift G) (h : ¬MartinLe F G) :
    OnCone fun x => ¬ActualTuringLe (F x) (G x) := by
  let U := {x | ActualTuringLe (F x) (G x)}
  have inv (x y : Cantor) (e : actualTapeDegreeSame x y) : x ∈ U ↔ y ∈ U := by
    have ef := f.respects x y (same.mpr e)
    have eg := g.respects x y (same.mpr e)
    exact ⟨fun h => (eq_le ef.symm).trans ((show ActualTuringLe _ _ from h).trans (eq_le eg)),
      fun h => (eq_le ef).trans ((show ActualTuringLe _ _ from h).trans (eq_le eg.symm))⟩
  exact (borel_cone_dichotomy_1073 U (reduce_borel f.measurable g.measurable) inv).resolve_left h

end IUA41
