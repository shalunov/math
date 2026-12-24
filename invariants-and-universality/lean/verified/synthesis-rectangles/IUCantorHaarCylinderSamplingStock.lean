import IUCantorHaarDyadicSectionsStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

def cantorXorShift (a x : Cantor) : Cantor := fun i=>cantorBitXor (a i) (x i)

theorem measurable_cantorXorShift (a : Cantor) : Measurable (cantorXorShift a) :=
  measurable_pi_iff.mpr fun i=>
    (measurable_of_countable (cantorBitXor (a i))).comp (measurable_pi_apply i)

private theorem bitXor_move_iff : ∀ x t y : Bool,
    cantorBitXor (cantorBitXor x t) y=t ↔ y=x := by decide

theorem cylinder_eq_of_xor_invariant (ν : Measure Cantor)
    (hν : ∀ a,ν.map (cantorXorShift a)=ν) (n : ℕ) (a b : Cantor) :
    ν (PiNat.cylinder a n)=ν (PiNat.cylinder b n) := by
  let t : Cantor := fun i=>cantorBitXor (a i) (b i)
  have hEq : cantorXorShift t ⁻¹' PiNat.cylinder b n = PiNat.cylinder a n := by
    ext x
    simp only [mem_preimage,PiNat.mem_cylinder_iff]
    exact forall_congr' fun i=>forall_congr' fun _=>bitXor_move_iff (a i) (b i) (x i)
  rw [←hEq,←Measure.map_apply (measurable_cantorXorShift t)
    (PiNat.isOpen_cylinder (fun _=>Bool) b n).measurableSet,hν t]

private def allCantorCylinders : Set (Set Cantor) := {s | ∃ x n,s=PiNat.cylinder x n}

private theorem allCantorCylinders_pi : IsPiSystem allCantorCylinders := by
  intro s hs t ht h
  rcases hs with ⟨a,n,rfl⟩
  rcases ht with ⟨b,m,rfl⟩
  obtain ⟨p,hp,hq⟩ := h
  refine ⟨p,max n m,?_⟩
  rw [←PiNat.mem_cylinder_iff_eq.mp hp,←PiNat.mem_cylinder_iff_eq.mp hq]
  rcases le_total n m with hh|hh
  · rw [max_eq_right hh,inter_eq_right.mpr (PiNat.cylinder_anti p hh)]
  · rw [max_eq_left hh,inter_eq_left.mpr (PiNat.cylinder_anti p hh)]

private theorem allCantorCylinders_generate :
    (inferInstance : MeasurableSpace Cantor)=generateFrom allCantorCylinders := by
  calc
    _ = borel Cantor := BorelSpace.measurable_eq
    _ = _ := (PiNat.isTopologicalBasis_cylinders (fun _=>Bool)).borel_eq_generateFrom

theorem probability_eq_haar_of_xor_invariant (ν : Measure Cantor) [IsProbabilityMeasure ν]
    (hν : ∀ a,ν.map (cantorXorShift a)=ν) : ν=fairHaar := by
  have z : PiNat.cylinder (fun _ : ℕ=>false) 0 = univ := by
    ext x
    simp
  apply Measure.ext_of_generateFrom_of_iUnion allCantorCylinders (fun _=>univ)
    allCantorCylinders_generate allCantorCylinders_pi
  · ext x
    exact ⟨fun _=>mem_univ _,fun _=>mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  · intro _
    exact ⟨fun _=>false,0,z.symm⟩
  · intro _
    exact measure_ne_top _ _
  · rintro s ⟨a,n,rfl⟩
    let x (q : BinaryWord n) (i : ℕ) : Bool := if hi : i<n then q ⟨i,hi⟩ else false
    let cell (q : BinaryWord n) := PiNat.cylinder (x q) n
    have cover : ⋃ q,cell q=univ := by
      ext y
      constructor
      · intro _
        trivial
      · intro _
        refine mem_iUnion.mpr ⟨cantorPrefix n y,PiNat.mem_cylinder_iff.mpr fun i hi=>?_⟩
        simp [x,cantorPrefix,hi]
    have disj : Pairwise (Disjoint on cell) := by
      intro q r hqr
      change Disjoint (cell q) (cell r)
      rw [Set.disjoint_left]
      intro y hy hz
      apply hqr
      funext i
      have he := (PiNat.mem_cylinder_iff.mp hy i i.isLt).symm.trans
        (PiNat.mem_cylinder_iff.mp hz i i.isLt)
      simpa [x,i.isLt] using he
    have mCell (q) : MeasurableSet (cell q) :=
      (PiNat.isOpen_cylinder (fun _=>Bool) (x q) n).measurableSet
    have hνCell (q) : ν (cell q)=ν (PiNat.cylinder a n) :=
      cylinder_eq_of_xor_invariant ν hν n _ _
    have hμCell (q) : fairHaar (cell q)=fairHaar (PiNat.cylinder a n) :=
      haar_cylinder_eq n _ _
    have p1 := measure_iUnion (μ:=ν) disj mCell
    have p2 := measure_iUnion (μ:=fairHaar) disj mCell
    simp only [cover,measure_univ,hνCell,hμCell,tsum_fintype,Finset.sum_const,nsmul_eq_mul] at p1 p2
    have cardPos : (0 : ℝ≥0∞) < (Fintype.card (BinaryWord n) : ℝ≥0∞) := by
      exact_mod_cast Fintype.card_pos
    have cardTop : (Fintype.card (BinaryWord n) : ℝ≥0∞)≠∞ := ENNReal.natCast_ne_top _
    exact (ENNReal.mul_right_inj cardPos.ne' cardTop).mp (p1.symm.trans p2)

/-- Insert the specified prefix and freely sample the entire later stream. -/
def fillCantorPrefix (n : ℕ) (a b : Cantor) : Cantor :=
  fun i=>if i<n then a i else b (i-n)

def dropCantorPrefix (n : ℕ) (b : Cantor) : Cantor := fun i=>b (i+n)

theorem fillCantorPrefix_continuous (n : ℕ) (a : Cantor) :
    Continuous (fillCantorPrefix n a) := by
  refine continuous_pi fun i=>?_
  by_cases h : i<n
  · simpa only [fillCantorPrefix,ite_eq_left h] using continuous_const
  · simpa only [fillCantorPrefix,ite_eq_right h] using continuous_apply (i-n)

theorem dropCantorPrefix_measurable (n : ℕ) : Measurable (dropCantorPrefix n) :=
  measurable_pi_iff.mpr fun i=>measurable_pi_apply (i+n)

theorem fill_drop_cantorPrefix_of_mem (n : ℕ) (a b : Cantor)
    (h : b∈PiNat.cylinder a n) : fillCantorPrefix n a (dropCantorPrefix n b)=b := by
  funext i
  by_cases hi : i<n
  · simpa [fillCantorPrefix,hi] using (PiNat.mem_cylinder_iff.mp h i hi).symm
  · simp [fillCantorPrefix,hi,dropCantorPrefix,Nat.sub_add_cancel (not_lt.mp hi)]

theorem haarCylinderProbability_xor_fixed (n : ℕ) (a t : Cantor)
    (ht : ∀ i<n,t i=false) :
    (haarCylinderProbability n a).map (cantorXorShift t)=haarCylinderProbability n a := by
  let C := cantorPrefixObservations.cell n a
  have mC := cantorPrefixObservations.cell_measurable n a
  have hC : cantorXorShift t ⁻¹' C=C := by
    rw [show C=PiNat.cylinder a n from cantorPrefixObservations_cell _ _]
    ext b
    simp only [mem_preimage,PiNat.mem_cylinder_iff]
    exact forall_congr' fun i=>forall_congr' fun hi=>by simp [cantorXorShift,cantorBitXor,ht i hi]
  have hm : (fairHaar.restrict C).map (cantorXorShift t)=fairHaar.restrict C := by
    ext S mS
    have he : cantorXorShift t ⁻¹' (S∩C) = (cantorXorShift t ⁻¹' S) ∩ C := by rw [preimage_inter,hC]
    rw [Measure.map_apply (measurable_cantorXorShift t) mS,
      Measure.restrict_apply (mS.preimage (measurable_cantorXorShift t)),Measure.restrict_apply mS,
      ←he,←Measure.map_apply (measurable_cantorXorShift t) (mS.inter mC)]
    exact congrFun (congrArg DFunLike.coe (JPCube.fairHaar_translate t)) _
  unfold haarCylinderProbability
  rw [Measure.map_smul _ (measurable_cantorXorShift t).aemeasurable,hm]

theorem map_drop_haarCylinderProbability (n : ℕ) (a : Cantor) :
    (haarCylinderProbability n a).map (dropCantorPrefix n)=fairHaar := by
  let μ := haarCylinderProbability n a
  let ν := μ.map (dropCantorPrefix n)
  let _ : IsProbabilityMeasure ν := ⟨by
    change μ.map (dropCantorPrefix n) univ=1
    rw [Measure.map_apply (dropCantorPrefix_measurable n) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply probability_eq_haar_of_xor_invariant ν
  intro t
  let t' : Cantor := fillCantorPrefix n (fun _=>false) t
  have ht' (i) (hi : i<n) : t' i=false := by simp [t',fillCantorPrefix,hi]
  have hComp : cantorXorShift t ∘ dropCantorPrefix n = dropCantorPrefix n ∘ cantorXorShift t' := by
    funext x i
    have h : ¬i+n<n := not_lt_of_ge (Nat.le_add_left _ _)
    simp [cantorXorShift,t',fillCantorPrefix,dropCantorPrefix,h]
  change (μ.map (dropCantorPrefix n)).map (cantorXorShift t)=μ.map (dropCantorPrefix n)
  rw [Measure.map_map (measurable_cantorXorShift t) (dropCantorPrefix_measurable n),hComp,
    ←Measure.map_map (dropCantorPrefix_measurable n) (measurable_cantorXorShift t'),
    haarCylinderProbability_xor_fixed n a t' ht']

/-- Filling the literal prefix converts a full independent Haar stream
to the correctly normalized physical law on that cylinder. -/
theorem map_fill_fairHaar (n : ℕ) (a : Cantor) :
    fairHaar.map (fillCantorPrefix n a)=haarCylinderProbability n a := by
  let μ := haarCylinderProbability n a
  have aeC : ∀ᵐ b ∂μ,b∈PiNat.cylinder a n := by
    have hzero : μ (cantorPrefixObservations.cell n a)ᶜ=0 := by
      dsimp only [μ,haarCylinderProbability]
      rw [Measure.smul_apply,Measure.restrict_apply ((cantorPrefixObservations.cell_measurable n a).compl),
        compl_inter_self,measure_empty,smul_zero]
    exact (measure_eq_zero_iff_ae_notMem.mp hzero).mono fun b hb=>by
      simpa only [mem_compl_iff,not_not,cantorPrefixObservations_cell] using hb
  have he : fillCantorPrefix n a ∘ dropCantorPrefix n =ᵐ[μ] id :=
    aeC.mono fun b hb=>fill_drop_cantorPrefix_of_mem n a b hb
  rw [←map_drop_haarCylinderProbability n a,
    Measure.map_map (fillCantorPrefix_continuous n a).measurable (dropCantorPrefix_measurable n),
    Measure.map_congr he,Measure.map_id]

#print axioms probability_eq_haar_of_xor_invariant
#print axioms map_fill_fairHaar
end
end InvariantsUniversality.Chapter4.Eggleston
