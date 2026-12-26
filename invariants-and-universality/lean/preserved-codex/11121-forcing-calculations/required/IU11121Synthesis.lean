import IU11121Bridge

/-! Consequences of disjoint blocks in the ordinary realization problem.
The hitting hypothesis concerns a single fixed partition into blocks.
It does not quantify over arbitrary infinite subsequences in the extension. -/
open Set MeasureTheory ProbabilityTheory Function unitInterval Cardinal Filter
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair
namespace IU11121.Colored
variable {X Y J : Type} [MeasurableSpace X] [MeasurableSpace Y]

def BlockHits (μ : Measure X) (r : J → X) (block : J × ℕ → J) : Prop :=
  Injective block ∧ ∀ S, MeasurableSet S → μ S ≠ 0 →
    ∃ C : Set J, C.Countable ∧ ∀ j, j ∉ C → ∃ n, r (block (j,n)) ∈ S

theorem many_hits {μ : Measure X} {r : J → X} {block : J × ℕ → J}
    (hb : BlockHits μ r block) (big : ℵ₀ < #J) (S : Set X)
    (mS : MeasurableSet S) (pos : μ S ≠ 0) : #J ≤ #(r ⁻¹' S) := by
  classical
  obtain ⟨C,hC,hit⟩ := hb.2 S mS pos
  let W := (univ \ C : Set J)
  have h : ℵ₀ < #(univ : Set J) := by rwa [mk_univ]
  have eq : #W = #J := (mk_sdiff_eq_left (aleph0_le_mk_set.mp h.le)
    ((mk_le_aleph0_iff.mpr hC).trans_lt h)).trans mk_univ
  let b (j : W) : r ⁻¹' S :=
    ⟨block (j.val, (hit j.val j.property.2).choose), (hit j.val j.property.2).choose_spec⟩
  have inj : Injective b := by
    intro j k he
    exact Subtype.ext (congrArg Prod.fst (hb.1 (congrArg Subtype.val he)))
  exact eq.ge.trans (mk_le_of_injective inj)

/-- The middle partial graph, before any kernel or atom choice. -/
theorem middle_pairs {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {r : J → X × Y} {block : J × ℕ → J}
    (hw : #J = ℵ₁) (hb : BlockHits (μ.prod ν) r block)
    (diagonal : ∀ j k, j ≠ k → (r j).1 ≠ (r k).1)
    (fresh : ∀ D, MeasurableSet D → (μ.prod ν) D = 0 →
      ∃ C : Set J, C.Countable ∧ ∀ j, j ∉ C → r j ∉ D) :
    InjOn Prod.fst (range r) ∧
    (∀ D, MeasurableSet D → (μ.prod ν) D = 0 → (range r ∩ D).Countable) ∧
    (∀ D, MeasurableSet D → (μ.prod ν) D ≠ 0 → (range r ∩ D).Nonempty) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ h
    exact congrArg r (Classical.byContradiction fun hne => diagonal j k hne h)
  · intro D mD z
    obtain ⟨C,hC,free⟩ := fresh D mD z
    apply (hC.image r).mono
    rintro _ ⟨⟨j,rfl⟩,h⟩
    exact ⟨j,Classical.byContradiction (fun n => free j n h),rfl⟩
  · intro D mD pos
    have big := hw.symm ▸ aleph0_lt_aleph_one
    have h := many_hits hb (J := J) big D mD pos
    obtain ⟨j,hj⟩ := Set.Infinite.nonempty (aleph0_le_mk_set.mp (big.le.trans h))
    exact ⟨r j,⟨j,rfl⟩,hj⟩

theorem agreement_consequences (agr : positiveContinuousAgreementOnReal) :
    printedEveryCountablyGeneratedExtensionHasExtreme ∧
      ∀ {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
        (f : ℝ → Z), (∃ θ ∈ rawGraphFamily uniformReal f,
          AffineExtremeLift (rawGraphFamily uniformReal f) θ) ∧
          ∀ Q : Kernel ℝ Z, IsMarkovKernel Q → rawGraphFamily uniformReal f = Principal uniformReal Q →
            (∀ᵐ x ∂uniformReal, ∃ y, Q x {y} ≠ 0) := by
  refine ⟨printed_positive_continuous_agreement_iff_extreme_enlargement.mp agr,?_⟩
  intro Z _ _ _ f
  have hw := positiveBorelAgreementOnUnit_iff_continuous.mpr
    (positiveContinuousAgreementOnUnit_iff_real.mpr agr)
  obtain ⟨g,mg,hg⟩ := positiveBorelAgreementOnUnit_full_selector hw f
  let θ := uniformReal.map fun x => (x,g x)
  have hm : θ ∈ rawGraphFamily uniformReal f :=
    (raw_graph_law_actual_membership uniformReal f g mg).mpr (hg.trans measure_univ.symm)
  have he := (rawGraphFamily_extreme_is_borel_selector uniformReal f θ hm).mpr
    ⟨g,mg,rfl,hg.trans measure_univ.symm⟩
  exact ⟨⟨θ,hm,he⟩,fun Q _ h => (extreme_constraint uniformReal Q f h θ hm he).2⟩

def Simultaneous (s : X → I) : Prop :=
  ∀ {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (Q : Kernel X Z) [IsMarkovKernel Q], ∃ T : X → I → Z,
      Measurable (uncurry T) ∧ (∀ x, volume.map (T x) = Q x) ∧
      UniversalTrace Q (fun x => T x (s x)) ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → NullSingletonClass μ →
        rawGraphFamily μ (fun x => T x (s x)) = Principal μ Q

theorem absent {s : X → I} (hs : Simultaneous s) (μ : Measure X)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ f : X → I, (rawGraphFamily μ f).Nonempty ∧
      ∀ θ ∈ rawGraphFamily μ f, ¬ AffineExtremeLift (rawGraphFamily μ f) θ := by
  let Q := Kernel.const X (volume : Measure I)
  obtain ⟨T,_,_,_,all⟩ := hs Q
  let f (x : X) := T x (s x)
  have eq : rawGraphFamily μ f = Principal μ Q := all μ inferInstance inferInstance
  refine ⟨f, ⟨μ ⊗ₘ Q, eq.symm ▸
    (show μ ⊗ₘ Q ∈ Principal μ Q from ⟨Measure.AbsolutelyContinuous.rfl,Measure.fst_compProd μ Q⟩)⟩,?_⟩
  intro θ hm he
  obtain ⟨x,y,hy⟩ := (extreme_constraint μ Q f eq θ hm he).2.exists
  exact hy (show (volume : Measure I) {y} = 0 from measure_singleton y)

theorem carlson_synthesis [StandardBorelSpace X] [Nonempty J] (hX : ¬ Countable X)
    (size : #J = ℵ_ 2) (ch : (𝔠 : Cardinal.{0}) = ℵ_ 2) (r : J → I) (block : J × ℕ → J)
    (support : X → Set J) (small : ∀ x, (support x).Countable)
    (hb : BlockHits volume r block)
    (avoid : ∀ D : Set (X × I), MeasurableSet D →
      ∃ C : Set J, C.Countable ∧ ∀ x j, j ∉ support x → j ∉ C →
        volume (Prod.mk x ⁻¹' D) = 0 → (x,r j) ∉ D) :
    ∃ idx color : X → J, Injective idx ∧ (∀ x, idx x ∉ support x) ∧
      ColoredSeed (r ∘ idx) color ∧ Simultaneous (r ∘ idx) ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → NullSingletonClass μ →
        ∃ f : X → I, (rawGraphFamily μ f).Nonempty ∧
          ∀ θ ∈ rawGraphFamily μ f, ¬ AffineExtremeLift (rawGraphFamily μ f) θ := by
  have hJ := size.trans ch.symm
  have big : ℵ₀ < #J := hJ.symm ▸ aleph0_lt_continuum
  obtain ⟨idx,col,inj,free,seed⟩ := shared hX hJ r support small
    (fun S mS pos => hJ.ge.trans (many_hits hb big S mS pos)) avoid
  have sim : Simultaneous (r ∘ idx) := by
    intro Z _ _ _ Q _
    have unct : ¬ Countable J := fun h => big.not_ge (mk_le_aleph0_iff.mpr h)
    obtain ⟨T,mt,law,tr⟩ := readout unct seed Q
    exact ⟨T,mt,law,tr,fun μ _ _ => trace_realizes Q _ tr μ⟩
  exact ⟨idx,col,inj,free,seed,sim,fun μ _ _ => absent sim μ⟩

#print axioms many_hits
#print axioms middle_pairs
#print axioms agreement_consequences
#print axioms absent
#print axioms carlson_synthesis
end IU11121.Colored
