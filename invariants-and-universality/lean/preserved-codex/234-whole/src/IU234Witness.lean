import IU234Rows

/-! Apply the published projection selector to the actual relation of a
single row without imposing a rank on its target. -/
open Set Filter Topology Function
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open scoped Classical
noncomputable section
namespace IU234.Direct

open MeasureTheory InvariantsUniversality.Chapter4.AnalyticBaire
universe u v

theorem local_provider (E : Tape → Tape → Prop)
    (fin : ∀ x y : Tape, {i | x i ≠ y i}.Finite → E x y) : Forwarded.{u} E := by
  intro R F f g mf hom mg red nonmeagre
  let := polish_tape
  let S : Set (Tape × F.X) := {p | R.rel (f p.1) (g p.2)}
  let A := collision R F f g
  have ms : MeasurableSet S :=
    R.graph.preimage ((mf.comp measurable_fst).prodMk (mg.comp measurable_snd))
  have eq : Prod.fst '' S = A := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,h,rfl⟩
      exact ⟨b,h⟩
    · rintro ⟨b,h⟩
      exact ⟨(x,b),h,rfl⟩
  have ne : S.Nonempty := by
    by_contra h
    have e : A = ∅ := by rw [← eq,Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact nonmeagre (show IsMeagre A by rw [e]; exact IsMeagre.empty)
  have ana := ms.analyticSet
  have transfer (x y : Tape) (h : R.rel (f x) (f y)) : x ∈ A ↔ y ∈ A := by
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,R.eqv.trans (R.eqv.symm h) hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,R.eqv.trans h hz⟩
  have aa : AnalyticSet A := by rw [← eq]; exact ana.image_of_continuous continuous_fst
  refine ⟨aa,fun x y h => transfer x y (hom x y (fin x y h)),?_⟩
  obtain ⟨a,ma,hit,off⟩ := @Collision.select_on_projection Tape F.X _ _
    (eventuallyMeasurableSpace (borel _) (residual Tape)) _ _ _ (fun _ h => analytic_baire h)
    _ ana ne
  rw [eq] at hit off
  have live (x : Tape) (hx : x ∈ A) : R.rel (f x) (g (a x)) := hit x hx
  refine ⟨a,fun _ ho => ma ho.measurableSet,?_,live⟩
  intro x y h
  have e := hom x y h
  have iffA := transfer x y e
  by_cases hx : x ∈ A
  · exact (red _ _).mpr (R.eqv.trans (R.eqv.symm (live x hx))
      (R.eqv.trans e (live y (iffA.mp hx))))
  · rw [off x y hx (mt iffA.mpr hx)]
    exact F.eqv.refl _

theorem density_provider : Forwarded.{u} Ed :=
  local_provider Ed (fun _ _ h => finite_zero h)

theorem weighted_provider (w : Weights) : Forwarded.{u} (Ew w) := by
  apply local_provider
  intro x y h
  apply summable_of_ne_finset_zero (s := h.toFinset)
  intro i hi
  have he : x i = y i := by
    by_contra hn
    exact hi (h.mem_toFinset.mpr hn)
  exact ite_eq_left he

theorem weighted (w : Weights) : Simultaneous.{u,v} (Ew w) VProduct :=
  from_forwarded (weighted_products w) (weighted_provider w)

end IU234.Direct
