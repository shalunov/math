import IUPrintedErasureSimulationAnalyticStock
import IUPrintedErasureAnalyticBadSectionsStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 4100000

/-- Read the prefix tree of a continuous analytic presentation at
the point x. Closed cylinder images keep each local test Borel. -/
def treeRead {X : Type u} [TopologicalSpace X] (f : BaireCode→X) (x : X) : TreeCode :=
  fun s=>decide (x∈closure (f '' cylinder s))

theorem treeRead_measurable {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : BaireCode→X) : Measurable (treeRead f) := by
  apply measurable_pi_iff.mpr
  intro s
  have e : (fun x=>treeRead f x s)= (closure (f '' cylinder s)).piecewise (fun _=>true) (fun _=>false) := by
    funext x
    by_cases h : x∈closure (f '' cylinder s) <;> simp [treeRead,Set.piecewise,h]
  rw [e]
  exact Measurable.piecewise isClosed_closure.measurableSet measurable_const measurable_const

theorem treeRead_hasBranch_iff {X : Type u} [TopologicalSpace X] [T2Space X] {f : BaireCode→X}
    (hf : Continuous f) (x : X) : HasBranch (treeRead f x) ↔ x∈range f := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    by_contra h
    obtain ⟨U,V,hU,hV,hpU,hxV,hDis⟩ := t2_separation h
    obtain ⟨n,hInside⟩ := cylinder_inside (hU.preimage hf) hpU
    have hClosed : closure (f '' cylinder (tape p n)) ⊆ Vᶜ := by
      apply closure_minimal _ hV.isClosed_compl
      rintro _ ⟨q,hq,rfl⟩
      exact fun hqV=>Set.disjoint_left.mp hDis (hInside hq) hqV
    exact hClosed (of_decide_eq_true (hp n)) hxV
  · rintro ⟨p,rfl⟩
    refine ⟨p,fun n=>?_⟩
    exact decide_eq_true (subset_closure ⟨p,mem_cylinder_tape p n,rfl⟩)

variable {X : Type u} {Y : Type v}
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The exact First Reflection instance needed by the printed erasing
argument. Countable fibers over every raw prefix are retained while
enlarging the whole analytic relation to a Borel one. -/
theorem analytic_countable_sections_borel_envelope {S : Set (X×Y)}
    (hS : AnalyticSet S) (hCount : ∀ x,{y | (x,y)∈S}.Countable) :
    ∃ B : Set (X×Y),MeasurableSet B ∧ S⊆B ∧ ∀ x,{y | (x,y)∈B}.Countable := by
  rw [AnalyticSet] at hS
  rcases hS with e|⟨f,hf,e⟩
  · refine ⟨∅,MeasurableSet.empty,by simp [e],?_⟩
    intro x
    simpa only [←e] using hCount x
  · let _ : PolishSpace RelCode := PolishSpace.mk
    let T := treeRead f
    have hT : Measurable T := treeRead_measurable f
    let G : Set ((RelCode×X)×Y) := {p | Simulates p.1.1 (T (p.1.2,p.2))}
    have hG : AnalyticSet G := by
      have h := simulations_analytic_family hT
      let a (p : (RelCode×X)×Y) : RelCode×(X×Y) := (p.1.1,(p.1.2,p.2))
      exact h.preimage ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd) :
        Continuous a)
    let Bad : Set RelCode := Prod.fst '' {p : RelCode×X | ¬{y | (p,y)∈G}.Countable}
    have hBad : AnalyticSet Bad :=
      (analytic_uncountable_sections_of_analytic hG).image_of_continuous continuous_fst
    have hWF (w : RelCode) (hw : w∈Bad) : WellFounded (decode w) := by
      by_contra h
      obtain ⟨⟨v,x⟩,hx,ev⟩ := hw
      change v=w at ev
      subst v
      have eh : {y | ((w,x),y)∈G}={y | (x,y)∈S} := by
        ext y
        change Simulates w (T (x,y)) ↔ (x,y)∈S
        rw [simulates_nonWF_iff w h _,treeRead_hasBranch_iff hf _,e]
      change ¬{y | ((w,x),y)∈G}.Countable at hx
      rw [eh] at hx
      exact hx (hCount x)
    obtain ⟨w,well,hGood⟩ := analytic_family_omits_WF hBad hWF
    let B : Set (X×Y) := {p | Simulates w (T p)}
    refine ⟨B,(simulates_WF_measurable w well).preimage hT,?_,?_⟩
    · intro p hp
      exact hasBranch_simulates w _ ((treeRead_hasBranch_iff hf p).2 (e.symm ▸ hp))
    · intro x
      by_contra h
      exact hGood ⟨(w,x),h,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.analytic_countable_sections_borel_envelope
