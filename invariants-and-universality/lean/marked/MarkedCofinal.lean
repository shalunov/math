module

public import MarkedFusion
public import VietorisImages

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.MarkedCompact
open JPCube MarkedRoster

def acceptedRuns (V : Set Row) : Set Run :=
  {r | ∀ a : fixedCarrier, Run.assembly r a.val ∈ V}

theorem fixedCarrier_nonempty : fixedCarrier.Nonempty := by
  let a (i : ℕ) : Cantor := fun k => decide (i = k)
  have ha : Injective a := by
    intro i j h
    have he := congrFun h i
    simpa [a,eq_comm] using he
  exact ⟨compactCode ⟨a,ha⟩,compactCode_mem_fixed _⟩

instance : CompactSpace fixedCarrier := isCompact_iff_compactSpace.mp fixedCarrier_compact
instance : Nonempty fixedCarrier := fixedCarrier_nonempty.to_subtype

theorem acceptedRuns_open {V : Set Row} (hV : IsOpen V) : IsOpen (acceptedRuns V) := by
  let f (p : Run × fixedCarrier) := Run.assembly p.1 p.2.val
  have hf : Continuous f := Run.continuous_assembly_joint.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine isOpen_iff_mem_nhds.mpr fun r hr => ?_
  have hsub : ({r} : Set Run) ×ˢ (univ : Set fixedCarrier) ⊆ f ⁻¹' V := by
    rintro ⟨s,a⟩ ⟨hs,_⟩
    obtain rfl := hs
    exact hr a
  obtain ⟨U,B,hU,_,hrU,hB,hUB⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (hV.preimage hf) hsub
  exact mem_of_superset (hU.mem_nhds (hrU (mem_singleton _)))
    (fun s hs a => show f (s,a) ∈ V from hUB (show (s,a) ∈ U ×ˢ B from ⟨hs,hB (mem_univ a)⟩))

noncomputable def patchAssembly {V : Set Row} (q : acceptedRuns V × fixedCarrier) : V :=
  ⟨Run.assembly q.1.val q.2.val,q.1.property q.2⟩

theorem patchAssembly_continuous {V : Set Row} :
    Continuous (patchAssembly (V := V)) :=
  (Run.continuous_assembly_joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

open CompactRectangles

noncomputable def rowFamily (V : Set Row) : Set (Candidate V) :=
  range (imageCandidate (patchAssembly (V := V)) patchAssembly_continuous)

theorem rowFamily_analytic {V : Set Row} (hV : IsOpen V) :
    MeasureTheory.AnalyticSet (rowFamily V) := by
  let _ : PolishSpace (acceptedRuns V) := (acceptedRuns_open hV).polishSpace
  exact MeasureTheory.analyticSet_range_of_polishSpace
    (continuous_imageCandidate _ patchAssembly_continuous)

theorem rowFamily_cofinal {V : Set Row} (hV : IsOpen V) (hVn : V.Nonempty)
    {D : Set V} (hD : D ∈ residual V) : ∃ K ∈ rowFamily V, K.val ⊆ D := by
  obtain ⟨r,hr⟩ := exists_run_cofinal hV hVn D hD
  let q : acceptedRuns V := ⟨r,fun a => (hr a).choose⟩
  refine ⟨imageCandidate (patchAssembly (V := V)) patchAssembly_continuous q,
    mem_range_self q,?_⟩
  intro x hx
  change x ∈ range (fun a : fixedCarrier => patchAssembly (q,a)) at hx
  obtain ⟨a,rfl⟩ := hx
  exact (hr a).choose_spec

theorem rowFamily_carrier {V : Set Row} {K : Candidate V} (hK : K ∈ rowFamily V) :
    ∃ f : Row → K.val, Continuous f ∧ Measurable f ∧
      (∀ a b, R (f a).val.val (f b).val.val ↔ R a b) ∧
      ∀ a b, ((f a).val.val).val 0 = ((f b).val.val).val 0 ↔ a.val 0 = b.val 0 := by
  obtain ⟨r,rfl⟩ := (show K ∈ range (imageCandidate (patchAssembly (V := V)) patchAssembly_continuous)
    from hK)
  let c (a : Row) : fixedCarrier := ⟨compactCode a,compactCode_mem_fixed a⟩
  let f (a : Row) : (imageCandidate (patchAssembly (V := V)) patchAssembly_continuous r).val :=
    ⟨patchAssembly (r,c a),mem_range_self (c a)⟩
  have hce : Continuous c := continuous_compactCode.subtype_mk _
  have hf : Continuous f := (patchAssembly_continuous.comp (continuous_const.prodMk hce)).subtype_mk _
  refine ⟨f,hf,hf.measurable,fun a b => ?_,fun a b => ?_⟩
  · exact (Run.assembly_relation r.val (compactCode a) (compactCode b)).trans
      (compactCode_relation a b)
  · exact (Run.assembly_head r.val (compactCode a) (compactCode b)).trans
      (by simp [compactCode_head,codeLetter_inj.eq_iff])

/-- Full `mr:row`: a locally cofinal analytic family of nonempty
compact carriers, preserving and reflecting both literal comparisons.
The maps are in fact continuous and cofinality does not require the
comeagre test to be Borel. -/
theorem marked_row {V : Set Row} (hV : IsOpen V) (hn : V.Nonempty) :
    ∃ A : Set (Candidate V), MeasureTheory.AnalyticSet A ∧
      (∀ K ∈ A, ∃ f : Row → K.val, Continuous f ∧ Measurable f ∧
        (∀ a b, R (f a).val.val (f b).val.val ↔ R a b) ∧
        ∀ a b, ((f a).val.val).val 0 = ((f b).val.val).val 0 ↔ a.val 0 = b.val 0) ∧
      (∀ D : Set V, D ∈ residual V → ∃ K ∈ A, K.val ⊆ D) :=
  ⟨rowFamily V,rowFamily_analytic hV,fun _ hK => rowFamily_carrier hK,
    fun _ hD => rowFamily_cofinal hV hn hD⟩

end InvariantsUniversality.MarkedCompact
