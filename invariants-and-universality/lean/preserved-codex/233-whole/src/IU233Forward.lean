import IU233Statement

/-! The one collision projection. On a positive projection its pointwise
selector factors the original observation through the specified product. -/
open Set Function Filter MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical
namespace InvariantsUniversality.Resampling.Collision

universe u v

open InvariantsUniversality.Chapter4.AnalyticBaire
variable {X : ℕ → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {I : BitIdeal ℕ} {Γ : RankClass} {α : Ordinal.{0}}

namespace Trial
variable (d : Trial.{u,v} X I Γ α)

omit [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem incidence_borel (j : d.J) : MeasurableSet (d.incidence j) :=
  d.borelR.preimage ((d.mf.comp measurable_fst).prodMk ((d.c j).mg.comp measurable_snd))

theorem incidence_analytic (j : d.J) [TopologicalSpace (d.c j).D] [PolishSpace (d.c j).D]
    [BorelSpace (d.c j).D] : AnalyticSet (d.incidence j) := (d.incidence_borel j).analyticSet

theorem hit_analytic (j : d.J) : AnalyticSet (d.hit j) :=
  (d.incidence_borel j).analyticSet_image measurable_fst

omit [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem hit_congr (j : d.J) {x y : Bank X} (h : d.R (d.f x) (d.f y)) :
    x ∈ d.hit j ↔ y ∈ d.hit j := by
  rw [d.hit_iff, d.hit_iff]
  exact ⟨fun ⟨z,hz⟩ => ⟨z,d.equivR.trans (d.equivR.symm h) hz⟩,
    fun ⟨z,hz⟩ => ⟨z,d.equivR.trans h hz⟩⟩

omit [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem hit_tail (fin : I.ContainsFinite) (j : d.J) (x y : Bank X)
    (h : {i | x i ≠ y i}.Finite) : x ∈ d.hit j ↔ y ∈ d.hit j :=
  d.hit_congr j (d.obs x y (fin _ h))

omit [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem avoid_of_small {L : Filter (Bank X)} [CountableInterFilter L]
    (small : ∀ j, (d.hit j)ᶜ ∈ L) : ∀ᶠ x in L, d.Avoids x := by
  have h : ∀ᶠ x in L, ∀ j, x ∉ d.hit j := eventually_countable_forall.mpr small
  exact h.mono fun x hx j y r => hx j ((d.hit_iff j x).mpr ⟨y,r⟩)

theorem collapse_of_hit {L : Filter (Bank X)} [CountableInterFilter L] [L.NeBot]
    (m : MeasurableSpace (Bank X))
    (ma : ∀ s : Set (Bank X), AnalyticSet s → @MeasurableSet _ m s)
    (erase : ∀ (Z : Type v) [TopologicalSpace Z] [PolishSpace Z]
      [MeasurableSpace Z] [BorelSpace Z] (k : Bank X → Z) (G : Z → Z → Prop),
      @Measurable _ _ m _ k → Observes I k G → Equivalence G →
      HasRank Γ α {p : Z × Z | G p.1 p.2} → OneClass L k G)
    (j : d.J) (full : d.hit j ∈ L) : OneClass L d.f d.R := by
  let := upgradeStandardBorel (d.c j).D
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem full
  obtain ⟨y,hy⟩ := (d.hit_iff j x).mp hx
  have hn : (d.incidence j).Nonempty := ⟨(x,y),hy⟩
  obtain ⟨w,mw,hw,off⟩ := @select_on_projection (Bank X) (d.c j).D _ _ m _ _ _
    ma _ (d.incidence_analytic j) hn
  have witness (a : Bank X) (ha : a ∈ d.hit j) : d.R (d.f a) ((d.c j).g (w a)) := hw a ha
  have obs : Observes I w (d.c j).F := by
    intro a b h
    have ab := d.obs a b h
    have equiv := d.hit_congr j ab
    by_cases ha : a ∈ d.hit j
    · exact ((d.c j).reduces _ _).mpr
        (d.equivR.trans (d.equivR.symm (witness a ha))
          (d.equivR.trans ab (witness b (equiv.mp ha))))
    · rw [off a b ha (mt equiv.mpr ha)]
      exact (d.c j).equivF.refl _
  let k (i : (d.c j).N) (a : Bank X) := (d.c j).read (w a) i
  have coord (i : (d.c j).N) : OneClass L (k i) ((d.c j).G i) := by
    apply erase _ _ _ _ _ ((d.c j).equivG i) ((d.c j).rankG i)
    · exact ((measurable_pi_apply i).comp (d.c j).mread).comp mw
    · exact fun a b h => ((d.c j).product _ _).mp (obs a b h) i
  unfold OneClass at coord
  choose z hz using coord
  have common : ∀ᶠ a in L, a ∈ d.hit j ∧ ∀ i, (d.c j).G i (z i) (k i a) :=
    Eventually.and full (eventually_countable_forall.mpr hz)
  obtain ⟨a,ha,za⟩ := common.exists
  refine ⟨d.f a, common.mono ?_⟩
  rintro b ⟨hb,zb⟩
  have fr : (d.c j).F (w a) (w b) := ((d.c j).product _ _).mpr fun i =>
    ((d.c j).equivG i).trans (((d.c j).equivG i).symm (za i)) (zb i)
  exact d.equivR.trans (witness a ha) (d.equivR.trans (((d.c j).reduces _ _).mp fr)
    (d.equivR.symm (witness b hb)))

end Trial

theorem category_inclusive [∀ i, Nontrivial (X i)]
    (fin : I.ContainsFinite) (no : NoProperExtension I Γ α) :
    Inclusive.{u,v} X I Γ α (residual (Bank X)) := by
  intro d
  by_cases small : ∀ j, IsMeagre (d.hit j)
  · exact Or.inr (d.avoid_of_small small)
  push Not at small
  obtain ⟨j,hj⟩ := small
  have full := category_tail_full (analytic_baire (d.hit_analytic j)) (d.hit_tail fin j) hj
  have : (residual (Bank X)).NeBot :=
    ⟨fun h => (dense_of_mem_residual (empty_mem_iff_bot.mpr h)).nonempty.ne_empty rfl⟩
  left
  apply d.collapse_of_hit (eventuallyMeasurableSpace (borel _) (residual (Bank X)))
    (fun _ h => analytic_baire h) _ j full
  intro Z _ _ _ _ k G mk obs eq rk
  exact (category_criterion X fin).mpr no Z k G (fun _ ho => mk ho.measurableSet) obs eq rk

theorem probability_inclusive (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (fin : I.ContainsFinite) (sep : Separated μ) (no : NoProperExtension I Γ α) :
    Inclusive.{u,v} X I Γ α (ae (Measure.infinitePi μ)) := by
  intro d
  let P := Measure.infinitePi μ
  by_cases small : ∀ j, P (d.hit j) = 0
  · exact Or.inr (d.avoid_of_small fun j => compl_mem_ae_iff.mpr (small j))
  push Not at small
  obtain ⟨j,hj⟩ := small
  have full : d.hit j ∈ ae P := mem_ae_iff.mpr ((measure_finite_change_zero_one μ
    (completed_analytic P (d.hit_analytic j)) (d.hit_tail fin j)).resolve_left hj)
  left
  apply d.collapse_of_hit (eventuallyMeasurableSpace inferInstance (ae P))
    (fun _ h => completed_analytic P h) _ j full
  intro Z _ _ _ _ k G mk obs eq rk
  exact (probability_criterion μ fin sep).mpr no Z k G (fun _ hs => mk hs) obs eq rk

end InvariantsUniversality.Resampling.Collision
