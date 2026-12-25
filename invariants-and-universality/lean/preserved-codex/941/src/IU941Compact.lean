import IUMarkedFreezeClassificationClauseIIStock

/-! Marked-roster classification 9.4.1(i), Source/marked-roster.tex, lines 17 and 49.
The Vietoris family uses the product of the compact templates of the row lemma.
The parameters keep the actual runs produced by the row fusion. -/

namespace InvariantsUniversality.MarkedFreeze.Compact941

open Set Function Filter TopologicalSpace MeasureTheory
open MarkedRoster (Row Base R sameBase)
open MarkedCompact CompactRectangles CompactProduct
open scoped Topology

noncomputable section

local instance : PolishSpace Row := polishRoster
local instance : SecondCountableTopology Row := secondCountableRow

def comparison (I : BorelNatIdeal) : Setoid Base := ⟨IdealHead I, idealHead_eqv I⟩

/-- Retention of a relation on nonmeager Borel restrictions in this presentation. -/
def Retains {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (F : X → X → Prop) : Prop :=
  ∀ A : Set X, MeasurableSet A → ¬ IsMeagre A →
    ∃ e : X → X, Measurable e ∧ range e ⊆ A ∧ ∀ x y, F x y ↔ F (e x) (e y)

private def Produced (K : Candidate Row) : Prop :=
  ∃ r : Run, ∀ a : fixedCarrier, Run.assembly r a.val ∈ K.val

private theorem produced_cofinal : LocallyCofinal Produced := by
  intro V hV hn D _ hD
  obtain ⟨K,⟨r,rfl⟩,hKD⟩ := rowFamily_cofinal hV hn hD
  refine ⟨_,⟨r.val,fun a => ?_⟩,hKD⟩
  exact ⟨patchAssembly (r,a),mem_range_self a,rfl⟩

private abbrev Parameters := ℕ → Run
private abbrev Template := ℕ → fixedCarrier

private def assemble (p : Parameters × Template) : Base :=
  fun i => Run.assembly (p.1 i) (p.2 i).val

private theorem assemble_continuous : Continuous assemble := by
  apply continuous_pi
  intro i
  have c : Continuous (fun p : Parameters × Template => (p.1 i,(p.2 i).val)) :=
    ((continuous_apply i).comp continuous_fst).prodMk
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  exact Run.continuous_assembly_joint.comp c

private def inside (V : Set Base) : Set Parameters :=
  {r | (imageCandidate assemble assemble_continuous r).val ⊆ V}

private theorem inside_open {V : Set Base} (hV : IsOpen V) : IsOpen (inside V) := by
  have h : IsOpen {K : Candidate Base | K.val ⊆ V} := by
    apply isOpen_generateFrom_of_mem
    exact Or.inl ⟨V,hV,rfl⟩
  exact h.preimage (continuous_imageCandidate assemble assemble_continuous)

private def inPatch {V : Set Base} (p : inside V × Template) : V :=
  ⟨assemble (p.1.val,p.2),p.1.property (mem_range_self p.2)⟩

private theorem inPatch_continuous {V : Set Base} : Continuous (inPatch (V := V)) :=
  (assemble_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

/-- A single analytic family independent of the ideal. -/
def carriers (V : Set Base) : Set (Candidate V) :=
  range (imageCandidate (inPatch (V := V)) inPatch_continuous)

theorem carriers_analytic {V : Set Base} (hV : IsOpen V) : AnalyticSet (carriers V) := by
  let : PolishSpace (inside V) := (inside_open hV).polishSpace
  exact analyticSet_range_of_polishSpace (continuous_imageCandidate _ inPatch_continuous)

theorem carriers_cofinal {V : Set Base} (hV : IsOpen V) (hn : V.Nonempty)
    {D : Set V} (hD : D ∈ residual V) : ∃ K ∈ carriers V, K.val ⊆ D := by
  obtain ⟨K,⟨L,hL,hKL⟩,hKD⟩ := local_fusion_of_any_profiles
    (fun _ : ℕ => Produced) (fun _ => produced_cofinal) hV hn hD
  choose r hr using hL
  have h (a : Template) : assemble (r,a) ∈ (ambientCandidate K).val := by
    rw [hKL]
    exact fun i _ => hr i (a i)
  let q : inside V := ⟨r,by
    rintro _ ⟨a,rfl⟩
    exact (Subtype.coe_image_subset _ _) (h a)⟩
  refine ⟨_,mem_range_self q,?_⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨x,hx,hxa⟩ := h a
  have he : x = inPatch (q,a) := Subtype.ext hxa
  change inPatch (q,a) ∈ D
  rw [← he]
  exact hKD hx

theorem carriers_carry (I : BorelNatIdeal) {V : Set Base} {K : Candidate V}
    (hK : K ∈ carriers V) : Carries (comparison I) K := by
  obtain ⟨r,rfl⟩ := hK
  let code (x : Base) : Template := fun i => ⟨compactCode (x i),compactCode_mem_fixed _⟩
  have hc : Continuous code := continuous_pi fun i =>
    (continuous_compactCode.comp (continuous_apply i)).subtype_mk _
  let f (x : Base) := inPatch (r,code x)
  have hf : Continuous f := inPatch_continuous.comp (continuous_const.prodMk hc)
  refine ⟨fun x => ⟨f x,mem_range_self (code x)⟩,hf.measurable.subtype_mk,fun x y => ?_⟩
  have hR : sameBase (f x).val (f y).val ↔ sameBase x y :=
    forall_congr' fun i => (Run.assembly_relation (r.val i) (compactCode (x i))
      (compactCode (y i))).trans (compactCode_relation _ _)
  have hH : headDifferences (f x).val (f y).val = headDifferences x y := by
    ext i
    exact not_congr ((Run.assembly_head (r.val i) (compactCode (x i))
      (compactCode (y i))).trans (by simp [compactCode_head,codeLetter_inj.eq_iff]))
  change IdealHead I x y ↔ IdealHead I (f x).val (f y).val
  rw [IdealHead,IdealHead,hR,hH]

theorem compact_carriers (I : BorelNatIdeal) :
    ∀ V : Set Base, IsOpen V → V.Nonempty →
      ∃ A : Set (Candidate V), AnalyticSet A ∧ cofinalFamily (comparison I) A := by
  intro V hV hn
  exact ⟨carriers V,carriers_analytic hV,fun _ => carriers_carry I,
    fun _ _ => carriers_cofinal hV hn⟩

#print axioms compact_carriers

end
end InvariantsUniversality.MarkedFreeze.Compact941
