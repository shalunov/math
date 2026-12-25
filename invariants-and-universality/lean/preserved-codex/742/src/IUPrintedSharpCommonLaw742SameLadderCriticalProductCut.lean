import IUChapter4ClosedOrdinalCorollariesStock
import IUPrintedSharpCommonLaw742ActualAnalyticPrefixHaarNecessity

/-! Reuse the same printed ladder at the source height and its critical
cut. This source does not replace a lower-height jump by a jump from
an unrelated instantiated ladder. -/

open Set Function Ordinal MeasureTheory Topology
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement

namespace InvariantsUniversality.Transport.SharpCommonLaw742

noncomputable section

universe u v w

/-- The public two-map construction preserves every actual prefix.
Keep that conclusion before taking the fixed zero second coordinate. -/
theorem actual_all_prefixes_analytic_canonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0 < a)
    {I : Type v} [Countable I] (K : I → Chapter1.Relation (ActualDiagram M))
    (hK : Chapter1.AnalyticCoarsenings (ActualPrefix M a) K) :
    ∃ (g : ActualDiagram M → ActualDiagram M) (j : I → Ordinal.{u}),
      Measurable g ∧ (∀ i, j i ≤ a) ∧
      (∀ s ≤ a, ∀ x y, ActualPrefix M s (g x) (g y) ↔ ActualPrefix M s x y) ∧
      (∀ i x y, K i (g x) (g y) ↔ ActualPrefix M (j i) x y) := by
  obtain ⟨H,j,mH,hj,hP,hRead⟩ :=
    actual_parameterized_bp_canonization_of_411 hc ha M K hK.equivalence hK.coarser
      (actual_analytic_coarsening_continuousBP hc M hK)
  let z : ℕ → Bool := fun _ => false
  exact ⟨fun x => H (x,z), j, mH.comp (measurable_id.prodMk measurable_const), hj,
    fun s hs x y => hP s hs (x,z) (y,z), fun i x y => hRead i (x,z) (y,z)⟩

/-- Read the product cut at any positive lower height using the
original top-height diagram. In particular it applies to t(a,b)
with the same ladder used for the endpoint. -/
theorem actual_same_ladder_subheight_product_cut {a t : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (ht : 0 < t) (hta : t ≤ a)
    {I : Type v} [Countable I] [Nonempty I]
    {Y : I → Type w} [∀ i, MeasurableSpace (Y i)] [∀ i, StandardBorelSpace (Y i)]
    (R : ∀ i, Chapter1.Relation (Y i)) (hR : ∀ i, Equivalence (R i))
    (hAna : ∀ i, AnalyticBorelGraph (R i)) :
    Chapter1.Reduces (FS M.L t).rel (ProductComparator R) ↔
      ∃ j : I → Ordinal.{u}, (∀ i, j i ≤ t) ∧ Chapter1.cut j univ = t ∧
        ∀ i, Chapter1.Reduces (IntervalCode M.L (j i)).rel (R i) := by
  let D := ActualDiagram M
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace D := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace D := actualDiagramBorel hc M
  have down : Chapter1.Reduces (ActualPrefix M t) (FS M.L t).rel := (M.initial t ht hta).2
  have up : Chapter1.Reduces (FS M.L t).rel (ActualPrefix M t) := (M.initial t ht hta).1
  constructor
  · intro h
    obtain ⟨f,mf,hf⟩ := down.trans h
    let K (i : I) (x y : D) := R i (f x i) (f y i)
    have hK : Chapter1.AnalyticCoarsenings (ActualPrefix M a) K := by
      refine ⟨?_,?_,?_⟩
      · intro i
        have mfi : Measurable (fun x => f x i) := (measurable_pi_apply i).comp mf
        have hi := hAna i
        unfold AnalyticBorelGraph at hi
        let := upgradeStandardBorel (Y i)
        exact Chapter1.analytic_preimage_measurable hi (mfi.prodMap mfi)
      · intro i
        exact ⟨fun x => (hR i).refl (f x i),(hR i).symm,(hR i).trans⟩
      · intro i x y hxy
        exact (hf x y).mp ((actualPrefixChain M).decreasing hta le_rfl hxy) i
    obtain ⟨g,j,mg,hj,hP,hRead⟩ := actual_all_prefixes_analytic_canonization M hc
      (ht.trans_le hta) K hK
    let c := Chapter1.cut j univ
    have hca : c ≤ a := Chapter1.cut_le_height hj univ
    have hRel (x y : D) : ActualPrefix M t x y ↔ ActualPrefix M c x y := by
      change ActualPrefix M t x y ↔ ActualPrefix M (Chapter1.cut j univ) x y
      rw [← Chapter1.prefix_joint (actualPrefixChain M) hj univ]
      exact (hP t hta x y).symm.trans ((hf (g x) (g y)).trans ⟨
        fun h i _ => (hRead i x y).mp (h i), fun h i => (hRead i x y).mpr (h i trivial)⟩)
    have htc : t ≤ c := by
      have hred : Chapter1.Reduces (ActualPrefix M t) (ActualPrefix M c) :=
        ⟨id,measurable_id,hRel⟩
      exact (positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L)
        ht hta hca).mp ((up.trans hred).trans
          (actual_initial_interval_equiv M hca).2)
    have hct : c ≤ t := by
      have hred : Chapter1.Reduces (ActualPrefix M c) (ActualPrefix M t) :=
        ⟨id,measurable_id,fun x y => (hRel x y).symm⟩
      have upC : Chapter1.Reduces (FS M.L c).rel (ActualPrefix M c) :=
        (M.initial c (ht.trans_le htc) hca).1
      exact (positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L)
        (ht.trans_le htc) hca hta).mp ((upC.trans hred).trans
          (actual_initial_interval_equiv M hta).2)
    have hcEq : c = t := le_antisymm hct htc
    refine ⟨j,fun i => (Chapter1.le_cut hj (show i ∈ (univ : Set I) from trivial)).trans hct,
      hcEq,fun i => (actual_initial_interval_equiv M (hj i)).1.trans ?_⟩
    exact ⟨fun x => f (g x) i, (measurable_pi_apply i).comp (mf.comp mg),
      fun x y => (hRead i x y).symm⟩
  · rintro ⟨j,hj,hcut,hRead⟩
    have hja (i : I) : j i ≤ a := (hj i).trans hta
    choose f mf hf using fun i => (actual_initial_interval_equiv M (hja i)).2.trans (hRead i)
    apply up.trans
    refine ⟨fun x i => f i x, measurable_pi_iff.2 mf, fun x y => ?_⟩
    have he := congrArg (fun b => ActualPrefix M b x y) hcut
    rw [← he, ← Chapter1.prefix_joint (actualPrefixChain M) hja univ]
    exact ⟨fun h i => (hf i x y).mp (h i trivial), fun h i _ => (hf i x y).mpr (h i)⟩

/-- The exact actual Borel setoid of the raw prefix, on the top diagram. -/
def actualRawPrefixSetoid {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (j : Ordinal.{u}) : Setoid (ActualDiagram M) :=
  ⟨ActualPrefix M j, prefixEquivalence M.L hc (printedDiagramSpec M.schedule) j⟩

def actualFSSetoid (L : LadderSystem.{u}) (b : Ordinal.{u}) : Setoid (FS L b).carrier :=
  ⟨(FS L b).rel,(FS L b).equiv⟩

/-- At the critical cut, a reducing copy of the actual J_b cannot be
contained in one joint class of the actual Borel prefixes. -/
theorem no_copy_in_actual_critical_prefix_joint_fibre {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (hb : 0 < b) (hba : b ≤ a) {I : Type v} (j : I → Ordinal.{u})
    (hj : ∀ i, j i ≤ badCutThreshold a b)
    (hcut : Chapter1.cut j univ = badCutThreshold a b) :
    ¬ ∃ r : BorelRelCopy (actualFSSetoid M.L b) (actualRawPrefixSetoid M hc a),
      ∀ i x y, (actualRawPrefixSetoid M hc (j i)).r (r.run x) (r.run y) := by
  rintro ⟨r,hr⟩
  let t := badCutThreshold a b
  have hta : t ≤ a := (badCutThreshold_mem (a := a) hb).1
  have ht : a < t+b := (badCutThreshold_mem (a := a) hb).2
  have hja (i : I) : j i ≤ a := (hj i).trans hta
  have hClass (x y : (FS M.L b).carrier) : ActualPrefix M t (r.run x) (r.run y) := by
    change ActualPrefix M (badCutThreshold a b) (r.run x) (r.run y)
    rw [← hcut, ← Chapter1.prefix_joint (actualPrefixChain M) hja univ]
    exact fun i _ => hr i x y
  let y₀ := r.run (FS M.L b).point
  let S := Chapter1.pointClass (ActualPrefix M t) y₀
  let g (x : (FS M.L b).carrier) : S := ⟨r.run x,hClass (FS M.L b).point x⟩
  have hred : Chapter1.Reduces (FS M.L b).rel
      (Chapter1.restrictRel (ActualPrefix M a) S) :=
    ⟨g,r.b.subtype_mk,fun x y => (r.rel x y).symm⟩
  have hupper := (actualClassMaximum hc M t a le_rfl).everyClass y₀
  have hTail : Chapter1.tail a t ≤ a := Ordinal.sub_le_self _ _
  have hbt : b ≤ Chapter1.tail a t :=
    (positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L)
      hb hba hTail).mp (hred.trans hupper)
  exact ht.not_ge ((Chapter1.tail_contains_iff hta).mp hbt)

end

end InvariantsUniversality.Transport.SharpCommonLaw742

#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.actual_all_prefixes_analytic_canonization
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.actual_same_ladder_subheight_product_cut
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.no_copy_in_actual_critical_prefix_joint_fibre
