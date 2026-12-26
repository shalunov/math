import IU923Category

/-! The Baire property of analytic sets via their closed witness relation.
The open part at the empty prefix misses only a meagre part of the set.
Off the countably many failures to extend a prefix, a point of this
open part determines a branch, and closedness recovers a witness. -/

open Set Filter MeasureTheory

namespace IU923

open Category

theorem analytic_open {A : Type} [TopologicalSpace A] [PolishSpace A] {S : Set A}
    (hs : AnalyticSet S) :
    ∃ U, IsOpen U ∧ ∀ᶠ x in residual A, x ∈ S ↔ x ∈ U := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isOpen_empty, Eventually.of_forall fun _ => Iff.rfl⟩
  let R : Set (A × B) := {p | f p.2 = p.1}
  have hR : IsClosed R := isClosed_eq (hf.comp continuous_snd) continuous_fst
  let T := prefixProjection R
  let U := fun s => core (T s)
  let D := fun s => ⋃ i : ℕ, U (s ++ [i])
  have hd (s) : U s ⊆ closure (D s) := by
    intro x hx
    refine mem_closure_iff.mpr fun V hv hxv => ?_
    by_contra hn
    apply core_local hx hv hxv
    refine (isMeagre_iUnion fun i : ℕ => core_exception (T (s ++ [i]))).mono ?_
    rintro y ⟨hyV, hy⟩
    obtain ⟨i, hi⟩ := proj_child R s hy
    exact mem_iUnion.mpr ⟨i, hi, fun hc => hn ⟨y, hyV, mem_iUnion.mpr ⟨i, hc⟩⟩⟩
  have hbad (s) : IsMeagre (U s \ D s) := by
    have ho : IsOpen (D s) := isOpen_iUnion fun _ => isOpen_interior
    have hm := boundary_meagre ho.isClosed_compl
    rw [frontier_compl] at hm
    apply hm.mono
    exact fun _ h => ⟨hd s h.1, fun hi => h.2 (interior_subset hi)⟩
  have hgood : ∀ᶠ x in residual A, ∀ s, x ∈ U s → ∃ i, x ∈ U (s ++ [i]) := by
    apply eventually_countable_forall.mpr
    intro s
    refine mem_of_superset (hbad s) ?_
    intro x hx hxu
    exact mem_iUnion.mp (show x ∈ D s from by_contra fun hn => hx ⟨hxu, hn⟩)
  have hroot : ∀ᶠ x in residual A, x ∈ T [] → x ∈ U [] :=
    mem_of_superset (core_exception (T [])) fun _ hx hxt => by_contra fun hn => hx ⟨hxt, hn⟩
  refine ⟨U [], isOpen_interior, (hroot.and hgood).mono fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw⟩
    exact hx.1 ⟨w, mem_cyl_iff.mpr rfl, hw⟩
  · intro hu
    obtain ⟨w, hw⟩ := branch (U := U) hu hx.2
    refine ⟨w, recover (x := x) (w := w) hR ?_⟩
    intro n
    exact mem_closure_iff.mpr fun V hv hxv => nonempty_of_not_isMeagre (core_local (hw n) hv hxv)

end IU923
