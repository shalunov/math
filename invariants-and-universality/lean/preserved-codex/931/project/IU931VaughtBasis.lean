import IU931VaughtDefs

/-! A compatible Polish refinement with a countable clopen basis whose
basic Vaught transforms are clopen. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set TopologicalSpace MeasureTheory

universe u w

private theorem make_clopen {X : Type u} [MeasurableSpace X] [t : TopologicalSpace X]
    [PolishSpace X] [BorelSpace X] {D : Set (Set X)} (hc : D.Countable)
    (hd : ∀ A ∈ D, MeasurableSet A) :
    ∃ r : TopologicalSpace X, r ≤ t ∧ @PolishSpace X r ∧ ∀ A ∈ D, @IsClopen X r A := by
  let : Countable D := hc.to_subtype
  choose m le pol closed opened using fun A : D => (hd A.val A.property).isClopenable
  obtain ⟨r, hr, hrt, hp⟩ := PolishSpace.exists_polishSpace_forall_le m le pol
  refine ⟨r, hrt, hp, fun A hA => ?_⟩
  exact ⟨(closed ⟨A, hA⟩).mono (hr _), (opened ⟨A, hA⟩).mono (hr _)⟩

private theorem clopen_finer {X : Type u} {t r : TopologicalSpace X} {A : Set X}
    (h : @IsClopen X t A) (le : r ≤ t) : @IsClopen X r A :=
  ⟨h.1.mono le, h.2.mono le⟩

variable {G : Type w} [Group G] [TopologicalSpace G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

theorem measurableSet_vaught (hm : Measurable (fun p : G × X => p.1 • p.2))
    {A : Set X} (hA : MeasurableSet A) {W : Set G} (hW : IsOpen W) :
    MeasurableSet (vaught A W) := by
  let := upgradeStandardBorel X
  exact BorelCategory.measurableSet_largeParameters (hA.preimage (hm.comp measurable_swap)) hW

/-- At each step make the previous basis and all its basic transforms clopen.
The union of the bases is a basis since any two stages admit a common refinement. -/
theorem exists_vaught_basis (hm : Measurable (fun p : G × X => p.1 • p.2))
    {D : Set (Set X)} (hc : D.Countable) (hd : ∀ A ∈ D, MeasurableSet A) :
    ∃ (t : TopologicalSpace X) (B : Set (Set X)), @PolishSpace X t ∧
      @borel X t = (inferInstance : MeasurableSpace X) ∧ B.Countable ∧
      @IsTopologicalBasis X t B ∧ D ⊆ B ∧ (∀ A ∈ B, @IsClopen X t A) ∧
      (∀ A ∈ B, ∀ W ∈ countableBasis G, @IsClopen X t (vaught A W)) := by
  let S := {t : TopologicalSpace X // @PolishSpace X t ∧
    @borel X t = (inferInstance : MeasurableSpace X)}
  let base (s : S) := @countableBasis X s.val s.property.1.toSecondCountableTopology
  have basis (s : S) : @IsTopologicalBasis X s.val (base s) :=
    @isBasis_countableBasis X s.val s.property.1.toSecondCountableTopology
  have cnt (s : S) : (D ∪ base s).Countable :=
    hc.union (@countable_countableBasis X s.val s.property.1.toSecondCountableTopology)
  have step (s : S) : ∃ r : S, r.val ≤ s.val ∧ ∀ A ∈ D ∪ base s,
      @IsClopen X r.val A ∧ ∀ W ∈ countableBasis G, @IsClopen X r.val (vaught A W) := by
    let : TopologicalSpace X := s.val
    let : PolishSpace X := s.property.1
    let : BorelSpace X := ⟨s.property.2.symm⟩
    have mb : ∀ A ∈ D ∪ base s, MeasurableSet A := by
      rintro A (h | h)
      · exact hd _ h
      · exact ((basis s).isOpen h).measurableSet
    have count := (cnt s).union ((cnt s).image2 (countable_countableBasis G) vaught)
    have test : ∀ A ∈ (D ∪ base s) ∪ image2 vaught (D ∪ base s) (countableBasis G),
        MeasurableSet A := by
      rintro A (h | ⟨U, hU, W, hW, rfl⟩)
      · exact mb A h
      · exact measurableSet_vaught hm (mb U hU) ((isBasis_countableBasis G).isOpen hW)
    obtain ⟨r, le, pol, cl⟩ := make_clopen count test
    have eq := (borel_eq_borel_of_le pol s.property.1 le).trans s.property.2
    exact ⟨⟨r, pol, eq⟩, le, fun A hA =>
      ⟨cl A (.inl hA), fun W hW => cl _ (.inr ⟨A, hA, W, hW, rfl⟩)⟩⟩
  choose next hn hcl using step
  let init : S := ⟨(upgradeStandardBorel X).toTopologicalSpace,
    (upgradeStandardBorel X).toPolishSpace, (eq_borel_upgradeStandardBorel X).symm⟩
  let s : ℕ → S := Nat.rec init (fun _ r => next r)
  let T (n : ℕ) := (s n).val
  have anti : Antitone T := antitone_nat_of_succ_le fun n => hn (s n)
  have hp : @PolishSpace X (⨅ n, T n) :=
    PolishSpace.iInf ⟨0, fun i => anti (Nat.zero_le i)⟩ (fun n => (s n).property.1)
  have le (n : ℕ) : (⨅ i, T i) ≤ T n := iInf_le T n
  have he := (borel_eq_borel_of_le hp (s 0).property.1 (le 0)).trans (s 0).property.2
  let B := ⋃ n, D ∪ base (s n)
  have sub (n : ℕ) : base (s n) ⊆ B := fun _ h => mem_iUnion.mpr ⟨n, .inr h⟩
  have cl (A : Set X) (hA : A ∈ B) :
      @IsClopen X (⨅ i, T i) A ∧
        ∀ W ∈ countableBasis G, @IsClopen X (⨅ i, T i) (vaught A W) := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hA
    obtain ⟨h, hv⟩ := hcl (s n) A hn
    exact ⟨clopen_finer h (le (n+1)), fun W hW => clopen_finer (hv W hW) (le (n+1))⟩
  refine ⟨⨅ i, T i, B, hp, he, countable_iUnion (fun n => cnt (s n)), ?_,
    fun _ h => mem_iUnion.mpr ⟨0, .inl h⟩, fun A h => (cl A h).1, fun A h => (cl A h).2⟩
  refine @IsTopologicalBasis.mk X (⨅ i, T i) B ?_ ?_ ?_
  · intro A hA U hU x hx
    obtain ⟨n, hA⟩ := mem_iUnion.mp hA
    obtain ⟨m, hU⟩ := mem_iUnion.mp hU
    let k := max (n+1) (m+1)
    let : TopologicalSpace X := T k
    have oA : @IsOpen X (T k) A :=
      (hcl (s n) A hA).1.2.mono (anti (le_max_left (n+1) (m+1)))
    have oU : @IsOpen X (T k) U :=
      (hcl (s m) U hU).1.2.mono (anti (le_max_right (n+1) (m+1)))
    obtain ⟨V, hV, hxV, hsub⟩ := (basis (s k)).exists_subset_of_mem_open hx (oA.inter oU)
    exact ⟨V, sub k hV, hxV, hsub⟩
  · let : TopologicalSpace X := T 0
    exact eq_univ_of_univ_subset <|
      (basis (s 0)).sUnion_eq.ge.trans (sUnion_mono (sub 0))
  · refine le_antisymm (le_generateFrom fun A hA => (cl A hA).1.2) (le_iInf fun n => ?_)
    let : TopologicalSpace X := T n
    exact (generateFrom_anti (sub n)).trans_eq (basis (s n)).eq_generateFrom.symm

end InvariantsUniversality.ProductsAndOrbit931
