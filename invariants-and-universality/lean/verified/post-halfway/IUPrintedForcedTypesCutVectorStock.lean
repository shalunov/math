import IUPrintedUnitCutChainStock
import IUChapter4ClosedOrdinalCorollariesStock

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

private theorem printedActual_prefix_inclusion_reflects {b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (hc : Countable (Rank b))
    {s t : Ordinal.{u}} (hs : s≤b) (ht : t≤b)
    (h : ∀ x y,ActualPrefix M t x y→ActualPrefix M s x y) :
    s≤t := by
  by_contra! hst
  have hPos : 0<s := zero_le.trans_lt hst
  have hRed : Chapter1.Reduces (ActualPrefix M s) (ActualPrefix M t) :=
    ⟨id,measurable_id,fun x y=>⟨fun e=>(actualPrefixChain M).decreasing hst.le hs e,h x y⟩⟩
  have hStart : Chapter1.Reduces (FS M.L s).rel (ActualPrefix M s) := (M.initial s hPos hs).1
  have hBad := (hStart.trans hRed).trans (actual_initial_interval_equiv M ht).2
  exact hst.not_ge ((positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L)
    hPos hs ht).mp hBad)

private theorem printedActual_successor_cut_span {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank b)) (ha : Countable (Rank a)) (hb : 0<b)
    (r : Rank a) {s t : Ordinal.{u}} (_hs : s≤b) (ht : t≤b)
    (g : ActualDiagram M→ActualDiagram N) (mg : Measurable g)
    (h₀ : ∀ x y,ActualPrefix N r.1 (g x) (g y) ↔ ActualPrefix M s x y)
    (h₁ : ∀ x y,ActualPrefix N (r.1+1) (g x) (g y) ↔ ActualPrefix M t x y) :
    t≤s+1 := by
  by_contra! hts
  let d := t-s
  have hd : d≤b := (Ordinal.sub_le_self _ _).trans ht
  have hgt : 1<d := Ordinal.lt_sub.mpr hts
  have hdp : 0<d := zero_lt_one.trans hgt
  obtain ⟨x,lo⟩ := (actualClassMaximum hc M s t ht).attained
  let U := Chapter1.pointClass (ActualPrefix M s) x
  let V := Chapter1.pointClass (ActualPrefix N r.1) (g x)
  let G (y : U) : V := ⟨g y.1,(h₀ x y.1).mpr y.2⟩
  have mG : Measurable G := (mg.comp measurable_subtype_coe).subtype_mk
  have tr : Chapter1.Reduces (Chapter1.restrictRel (ActualPrefix M t) U)
      (Chapter1.restrictRel (ActualPrefix N (r.1+1)) V) :=
    ⟨G,mG,fun y z=>(h₁ y.1 z.1).symm⟩
  have up := (actualClassMaximum ha N r.1 (r.1+1) (printedAfterLevel r).2).everyClass (g x)
  rw [Chapter1.tail,Ordinal.add_sub_cancel] at up
  have bad := lo.trans (tr.trans up)
  rw [Chapter1.tail] at bad
  change Chapter1.Reduces (IntervalCode M.L d).rel (IntervalCode N.L 1).rel at bad
  have same : IntervalCode N.L 1=IntervalCode M.L 1 := by
    rw [IntervalCode,IntervalCode,ite_eq_right one_ne_zero,ite_eq_right one_ne_zero]
    rw [←zero_add (1 : Ordinal.{u}),fs_add_one,fs_add_one,fs_zero,fs_zero]
  rw [same,IntervalCode,ite_eq_right hdp.ne'] at bad
  have h1b : 1≤b := by
    have q : Order.succ (0 : Ordinal.{u})≤b := Order.succ_le_of_lt hb
    simpa only [Order.succ_eq_add_one,zero_add] using q
  exact hgt.not_ge ((positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L)
    hdp hd h1b).mp bad)

/-- First paragraph of the forced-types proof: canonize all actual output
prefix kernels, with both endpoints, strict-cofinal limits, and unit steps.
No claim about what individual pair colors must occur is used here. -/
theorem printedForcedTypes_actual_cut_vector {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Rank b)) (ha : Countable (Rank a)) (hb : 0<b)
    (f : ActualDiagram M→ActualDiagram N) (mf : Measurable f)
    (red : ∀ x y,ActualPrefix M b x y↔ActualPrefix N a (f x) (f y)) :
    ∃ (g : ActualDiagram M→ActualDiagram M) (J : PrintedUnitCutChain a b),
      Measurable g ∧
      (∀ x y,ActualPrefix M b x y↔ActualPrefix M b (g x) (g y)) ∧
      ∀ r x y,ActualPrefix N r.1 (f (g x)) (f (g y)) ↔ ActualPrefix M (J.cut r) x y := by
  let _ : Countable (Rank b) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  let _ : Countable (Iic a) := by
    apply countable_coe_iff.mpr
    apply (ha.to_set.insert a).mono
    intro x hx
    exact (le_iff_eq_or_lt.mp (mem_Iic.mp hx)).elim (fun h=>mem_insert_iff.mpr (Or.inl h)) (fun h=>mem_insert_of_mem _ h)
  let K (r : Iic a) (x y : ActualDiagram M) := ActualPrefix N r.1 (f x) (f y)
  have hK : Chapter1.AnalyticCoarsenings (ActualPrefix M b) K := by
    refine ⟨fun r=>((prefixBorel N.L ha (printedDiagramSpec N.schedule) r.1).preimage (mf.prodMap mf)).analyticSet,
      ?_,?_⟩
    · intro r
      let E := prefixEquivalence N.L ha (printedDiagramSpec N.schedule) r.1
      exact ⟨fun x=>E.refl (f x),fun e=>E.symm e,fun e e'=>E.trans e e'⟩
    · intro r x y h
      exact (actualPrefixChain N).decreasing r.2 le_rfl ((red _ _).mp h)
  obtain ⟨g,j,mg,bound,self,read⟩ := actual_analytic_canonization_of_411 hc hb M K hK
  have reflect {s t : Ordinal.{u}} (hs : s≤b) (ht : t≤b)
      (H : ∀ x y,ActualPrefix M t x y→ActualPrefix M s x y) : s≤t :=
    printedActual_prefix_inclusion_reflects M hc hs ht H
  have mono : Monotone j := by
    intro p q pq
    apply reflect (bound p) (bound q)
    intro x y e
    exact (read p x y).mp ((actualPrefixChain N).decreasing pq q.2 ((read q x y).mpr e))
  have zero : j (printedZeroLevel a)=0 := by
    apply le_antisymm _ zero_le
    apply reflect (bound _) zero_le
    intro x y _
    exact (read _ x y).mp ((actualPrefixChain N).zero _ _)
  have top : j (printedLastLevel a)=b := by
    apply le_antisymm (bound _)
    apply reflect le_rfl (bound _)
    intro x y h
    exact (self x y).mpr ((red (g x) (g y)).mpr ((read (printedLastLevel a) x y).mpr h))
  have lim (r : Iic a) (hl : IsSuccLimit r.1) (t : Ordinal.{u}) (ht : t<j r) :
      ∃ s : Iic a,s.1<r.1 ∧ t<j s := by
    by_contra! no
    apply ht.not_ge
    apply reflect (bound _) (ht.le.trans (bound r))
    intro x y h
    apply (read r x y).mp
    apply ((actualPrefixChain N).limit hl r.2 _ _).mpr
    intro v hv
    have hv' : v≤a := hv.le.trans r.2
    let z : Iic a := ⟨v,hv'⟩
    exact (read z x y).mpr ((actualPrefixChain M).decreasing (no z hv) (ht.le.trans (bound r)) h)
  let J : PrintedUnitCutChain a b := ⟨j,mono,zero,top,fun r=>
    printedActual_successor_cut_span M N hc ha hb r (bound _) (bound _) (f∘g) (mf.comp mg)
      (read (printedBeforeLevel r)) (read (printedAfterLevel r)),lim⟩
  exact ⟨g,J,mg,self,read⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedForcedTypes_actual_cut_vector
