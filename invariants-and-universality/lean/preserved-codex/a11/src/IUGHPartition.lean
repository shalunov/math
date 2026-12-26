import IUGHCopy
import IUGHASI

/-! Preservation of forests and hyperfiniteness in the disjoint union
of induced subgraphs over the fixed Borel coordinates. -/
namespace IUA11
open GH Set SimpleGraph

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {G : SimpleGraph X}

theorem forest_large [StandardBorelSpace X]
    (acyc : G.IsAcyclic) (bad : ¬ ∃ d, Dim G d) : ¬ Countable X := by
  intro h
  apply bad
  refine ⟨1,?_⟩
  intro r hr
  obtain ⟨c,mc,hc⟩ := IUGHForestBands.forest_bands_measurable G acyc r hr
  let e : Fin 2 → Bool := fun j => decide (j = 1)
  refine ⟨fun i => {x | c x = e i},4*r,fun i => measurableSet_eq_fun mc measurable_const,
    ?_,fun i => hc (e i)⟩
  intro x
  cases he : c x with
  | false => exact ⟨0,he⟩
  | true => exact ⟨1,he⟩

theorem forest_product_large [StandardBorelSpace X]
    (acyc : G.IsAcyclic) (bad : ¬ ∃ d, Dim G d) : ¬ Countable (Par × X) := by
  intro h
  have : Countable X := Function.Injective.countable (f := fun x : X => ((0 : Par),x))
    (fun _ _ he => congrArg Prod.snd he)
  exact forest_large acyc bad this

private theorem fibers_label (e : Y ≃ᵐ Par × X) {C : Set (Par × X)} {u v : Y}
    (w : (fibers G e C).Walk u v) : (e u).1 = (e v).1 := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact h.1.trans ih

theorem fibers_acyclic (h : G.IsAcyclic) (e : Y ≃ᵐ Par × X) (C : Set (Par × X)) :
    (fibers G e C).IsAcyclic := by
  classical
  intro v w hw
  let T := {u : Y | (e v).1 = (e u).1}
  have mm (u : Y) (hu : u ∈ w.support) : u ∈ T := fibers_label e (w.takeUntil u hu)
  let f : ((fibers G e C).induce T) →g G :=
    ⟨fun x => (e x.val).2, by intro x y z; exact z.2.2.2⟩
  have hf : Function.Injective f := fun x y hh =>
    Subtype.ext (e.injective (Prod.ext (x.property.symm.trans y.property) hh))
  have ht : ((fibers G e C).induce T).IsAcyclic := h.comap f hf
  apply ht (w.induce T mm)
  apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce T).toHom)
  rw [Walk.map_induce]
  exact hw

/-- Intersect the pulled-back approximants with the new reachability relation.
This cuts old classes both at fiber boundaries and wherever a section splits
an old component. -/
theorem fibers_hyperfinite [StandardBorelSpace X] [StandardBorelSpace Y] [G.LocallyFinite]
    {K : Exhaust G} (h : Borels G K) (e : Y ≃ᵐ Par × X) {C : Set (Par × X)}
    (mc : MeasurableSet C) :
    ∃ K' : Exhaust (fibers G e C), Borels (fibers G e C) K' := by
  let D := fibers G e C
  let p : D →g G := ⟨fun y => (e y).2, by intro u v he; exact he.2.2.2⟩
  have mf : Measurable (fun z : Y × Y => e z.1) := e.measurable.comp measurable_fst
  have ms : Measurable (fun z : Y × Y => e z.2) := e.measurable.comp measurable_snd
  have ma : MeasurableSet {z : Y × Y | D.Adj z.1 z.2} :=
    (measurableSet_eq_fun mf.fst ms.fst).inter ((mc.preimage mf).inter
      ((mc.preimage ms).inter (h.adj.preimage (mf.snd.prodMk ms.snd))))
  have mr : MeasurableSet {z : Y × Y | D.Reachable z.1 z.2} := by
    refine (MeasurableSet.iUnion (meas_near (quantLF ma) ma)).congr (Set.ext fun z => ?_)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_,hv⟩ => near_reach hv,fun hv => ⟨_,hv.coe_dist_eq_edist.symm.le⟩⟩
  let R (i : ℕ) (u v : Y) := D.Reachable u v ∧ K.rel i (e u).2 (e v).2
  have eqv i : Equivalence (R i) :=
    ⟨fun _ => ⟨.rfl,(K.eqv i).refl _⟩, fun a => ⟨a.1.symm,(K.eqv i).symm a.2⟩,
      fun a b => ⟨a.1.trans b.1,(K.eqv i).trans a.2 b.2⟩⟩
  have fin i u : {v | R i u v}.Finite := by
    apply ((K.fin i (e u).2).image (fun x => e.symm ((e u).1,x))).subset
    intro v hv
    obtain ⟨w⟩ := hv.1
    refine ⟨(e v).2,hv.2,?_⟩
    change e.symm ((e u).1,(e v).2) = v
    rw [fibers_label e w,Prod.mk.eta,e.symm_apply_apply]
  have reach u v : D.Reachable u v ↔ ∃ i, R i u v := by
    constructor
    · intro hr
      obtain ⟨i,hi⟩ := (K.reach _ _).mp (hr.map p)
      exact ⟨i,hr,hi⟩
    exact fun ⟨_,hr,_⟩ => hr
  let L : Exhaust D := ⟨R,eqv,by intro i j hij u v g; exact ⟨g.1,K.inc hij g.2⟩,fin,reach⟩
  exact ⟨L,ma,fun i => mr.inter ((h.rel i).preimage (mf.snd.prodMk ms.snd))⟩

end IUA11
