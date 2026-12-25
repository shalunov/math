import IUPrintedDiffuse743NativePrimeControls

/-! Least-Supports.tex, lines 84–96. On the actual prime tape, an
invariant event is independent of each finite prefix. The category
assertion uses the public finite-flip zero-one argument on the whole tape. -/

open Set Function Filter MeasureTheory Topology
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (fairHaar)

namespace InvariantsUniversality.PrimeExtension

noncomputable section

/-- The same mass over every initial word, since finitely many bit flips
take any such word to any other without changing the invariant event. -/
private theorem smooth_prefix_mass (A : Set Cantor) (m : MeasurableSet A)
    (h : ∀ x y, (bitsDiff x y).Finite → (x ∈ A ↔ y ∈ A))
    (n : ℕ) (a : PrimeWord n) :
    fairHaar A = (Fintype.card (PrimeWord n) : ℝ≥0∞) * fairHaar (A ∩ cubeCell ⟨n,a⟩) := by
  let C (b : PrimeWord n) := A ∩ cubeCell ⟨n,b⟩
  have mc (b : PrimeWord n) : MeasurableSet (C b) :=
    m.inter (cubeCell_open _).measurableSet
  have same (b : PrimeWord n) : fairHaar (C b) = fairHaar (C a) := by
    let t : Cantor := fun i => if hi : i < n then decide (a ⟨i,hi⟩ ≠ b ⟨i,hi⟩) else false
    have fin (x : Cantor) : (bitsDiff x (bitShift t x)).Finite := by
      apply (Set.finite_lt_nat n).subset
      intro i hi
      by_contra hn
      change ¬ i < n at hn
      exact hi (by simp [bitShift,t,hn])
    have ht : bitShift t ⁻¹' C a = C b := by
      ext x
      change (bitShift t x ∈ A ∧ wordRead n (bitShift t x) = a) ↔
        (x ∈ A ∧ wordRead n x = b)
      refine and_congr (h x _ (fin x)).symm ?_
      rw [funext_iff,funext_iff]
      apply forall_congr'
      intro i
      simp only [wordRead,bitShift,t,dite_eq_left i.isLt,Fin.eta]
      cases a i <;> cases b i <;> cases x i <;> decide
    rw [← ht]
    exact (shift_preserving t).measure_preimage (mc a).nullMeasurableSet
  have dj : Pairwise (Disjoint on C) := by
    intro b c hne
    exact disjoint_left.mpr fun _ hb hc => hne (hb.2.symm.trans hc.2)
  have hs : (⋃ b, C b) = A := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hx⟩ => hx.1,fun hx => ⟨wordRead n x,hx,rfl⟩⟩
  calc
    fairHaar A = fairHaar (⋃ b, C b) := congrArg fairHaar hs.symm
    _ = ∑' b, fairHaar (C b) := measure_iUnion dj mc
    _ = _ := by
      simp only [same,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rfl

private theorem smooth_prefix_independent (A : Set Cantor) (m : MeasurableSet A)
    (h : ∀ x y, (bitsDiff x y).Finite → (x ∈ A ↔ y ∈ A)) :
    fairHaar.restrict A = fairHaar A • fairHaar := by
  let B : Set (Set Cantor) := {s | ∃ (x : Cantor) (n : ℕ), s = PiNat.cylinder x n}
  have piB : IsPiSystem B := by
    rintro _ ⟨x,n,rfl⟩ _ ⟨y,k,rfl⟩ ⟨z,hx,hy⟩
    rw [← PiNat.mem_cylinder_iff_eq.mp hx, ← PiNat.mem_cylinder_iff_eq.mp hy]
    rcases le_total n k with hnk | hkn
    · exact ⟨z,k,inter_eq_right.mpr (PiNat.cylinder_anti z hnk)⟩
    · exact ⟨z,n,inter_eq_left.mpr (PiNat.cylinder_anti z hkn)⟩
  have basis := PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)
  apply MeasureTheory.ext_of_generate_finite B
    ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace Cantor) = borel _).trans
      basis.borel_eq_generateFrom) piB
  · rintro _ ⟨x,n,rfl⟩
    let a := wordRead n x
    have ht := smooth_prefix_mass univ MeasurableSet.univ
      (fun _ _ _ => Iff.rfl) n a
    rw [measure_univ, univ_inter] at ht
    rw [← cubeCell_equals_cylinder, Measure.restrict_apply (cubeCell_open _).measurableSet,
      Measure.smul_apply, smul_eq_mul, inter_comm, smooth_prefix_mass A m h n a,
      mul_comm (Fintype.card (PrimeWord n) : ℝ≥0∞), mul_assoc, ← ht, mul_one]
  · rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]

theorem smooth_single_row_zero_one (A : Set Cantor) (m : MeasurableSet A)
    (h : ∀ x y, (bitsDiff x y).Finite → (x ∈ A ↔ y ∈ A)) :
    fairHaar A = 0 ∨ fairHaar Aᶜ = 0 := by
  have q := congrArg (fun μ : Measure Cantor => μ Aᶜ) (smooth_prefix_independent A m h)
  change fairHaar.restrict A Aᶜ = (fairHaar A • fairHaar) Aᶜ at q
  rw [Measure.restrict_apply m.compl, compl_inter_self, measure_empty, Measure.smul_apply,
    smul_eq_mul] at q
  exact mul_eq_zero.mp q.symm

/-- The Haar and category values of the same observation may differ. -/
theorem smooth_single_row_typical (f : Cantor → Cantor) (mf : Measurable f)
    (hf : ∀ x y, (bitsDiff x y).Finite → f x = f y) :
    (∃ u : Cantor, ∀ᵐ x ∂JPCube.fairHaar, f x = u) ∧
    (∃ v : Cantor, ∀ᶠ x in residual Cantor, f x = v) := by
  constructor
  · have bit (n : ℕ) : ∃ b : Bool, ∀ᵐ x ∂fairHaar, f x n = b := by
      let A := {x | f x n = true}
      have m : MeasurableSet A := ((measurable_pi_apply n).comp mf) (measurableSet_singleton true)
      have h (x y : Cantor) (e : (bitsDiff x y).Finite) : x ∈ A ↔ y ∈ A := by
        change f x n = true ↔ f y n = true
        rw [hf x y e]
      rcases smooth_single_row_zero_one A m h with hz | ho
      · have hno : ∀ᵐ x ∂fairHaar, x ∉ A := by
          change Aᶜ ∈ ae fairHaar
          rwa [mem_ae_iff,compl_compl]
        exact ⟨false,hno.mono fun x hx => Bool.eq_false_iff.mpr hx⟩
      · exact ⟨true,show A ∈ ae fairHaar from mem_ae_iff.mpr ho⟩
    choose u hu using bit
    exact ⟨u,(eventually_countable_forall.mpr hu).mono fun _ h => funext h⟩
  · obtain ⟨v,hv⟩ := AnchorLookup.e0_generically_constant_on_residual
      (C := (univ : Set Cantor)) MeasurableSet.univ univ_mem
      (f := fun x => f x.val) (mf.comp measurable_subtype_coe) (fun x y h => hf _ _ h)
    exact ⟨v,mem_of_superset hv fun _ ⟨_,e⟩ => e⟩

end

#print axioms smooth_single_row_zero_one
#print axioms smooth_single_row_typical

end InvariantsUniversality.PrimeExtension
