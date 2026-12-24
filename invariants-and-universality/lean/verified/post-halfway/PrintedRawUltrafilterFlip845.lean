import PrintedRawMissingFairSplit841

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.UltrafilterRepresentation
noncomputable section

def rawCylinderBank : Set (Set Tape) :=
  {K | ∃ (n : ℕ) (a : Fin n→Bool), K=bitCylinder a}

theorem rawCylinderBank_basis : IsTopologicalBasis rawCylinderBank := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨n,a,rfl⟩
    exact (bitCylinder_isClopen a).2
  · intro r V hr ho
    obtain ⟨n,_,hv⟩ := InvariantsUniversality.JPCube.exists_prefix ho hr 0
    refine ⟨bitCylinder (fun i : Fin n=>r i),⟨n,_,rfl⟩,fun _=>rfl,?_⟩
    rwa [bitCylinder_center]

theorem rawCylinderBank_pi : IsPiSystem rawCylinderBank := by
  rintro _ ⟨n,a,rfl⟩ _ ⟨m,b,rfl⟩ ⟨r,hr,hs⟩
  have an : bitCylinder a=PiNat.cylinder r n := bitCylinder_of_mem hr
  have bm : bitCylinder b=PiNat.cylinder r m := bitCylinder_of_mem hs
  rcases le_total n m with h|h
  · have hsub : bitCylinder b⊆bitCylinder a := by
      rw [an,bm]
      exact PiNat.cylinder_anti r h
    rw [inter_eq_right.mpr hsub]
    exact ⟨m,b,rfl⟩
  · have hsub : bitCylinder a⊆bitCylinder b := by
      rw [an,bm]
      exact PiNat.cylinder_anti r h
    rw [inter_eq_left.mpr hsub]
    exact ⟨n,a,rfl⟩

theorem fair_preimage_raw_flip_null (g : Tape) {A : Set Tape}
    (meas : NullMeasurableSet A fairHaar) : fairHaar (rawXor g ⁻¹' A)=fairHaar A := by
  have e : fairHaar.map (rawXor g)=fairHaar := InvariantsUniversality.JPCube.fairHaar_translate g
  have h : NullMeasurableSet A (fairHaar.map (rawXor g)) := e.symm ▸ meas
  rw [←Measure.map_apply₀ (rawXor_translate_cont g).measurable.aemeasurable h,e]

def wordExtension {n : ℕ} (a : Fin n→Bool) : Tape :=
  fun k=>if h : k<n then a ⟨k,h⟩ else false

theorem flipWord_preimage {n : ℕ} (a b : Fin n→Bool) :
    rawXor (rawXor (wordExtension a) (wordExtension b)) ⁻¹' bitCylinder b=bitCylinder a := by
  ext r
  change (∀ i : Fin n,rawXor (rawXor (wordExtension a) (wordExtension b)) r i=b i) ↔
    ∀ i : Fin n,r i=a i
  have w (i : Fin n) : rawXor (wordExtension a) (wordExtension b) i=
      if a i then !(b i) else b i := by simp [rawXor,wordExtension,i.isLt]
  constructor
  · intro z i
    have h := z i
    change (if rawXor (wordExtension a) (wordExtension b) i then !(r i) else r i)=b i at h
    rw [w] at h
    cases ea : a i <;> cases eb : b i <;> cases er : r i <;> simp_all
  · intro z i
    change (if rawXor (wordExtension a) (wordExtension b) i then !(r i) else r i)=b i
    rw [w,z i]
    cases ea : a i <;> cases eb : b i <;> rfl

theorem finite_flip_zero_one (A : Set Tape) (meas : NullMeasurableSet A fairHaar)
    (invariant : ∀ g : Tape,(∃ n : ℕ,∀ i ≥ n,g i=false) → rawXor g ⁻¹' A=A) :
    fairHaar A=0 ∨ fairHaar A=1 := by
  let η := fairHaar.restrict A
  have equal : η = fairHaar A • fairHaar := by
    apply MeasureTheory.ext_of_generate_finite rawCylinderBank
      ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace Tape)=borel _).trans
        rawCylinderBank_basis.borel_eq_generateFrom) rawCylinderBank_pi
    · rintro _ ⟨n,a,rfl⟩
      let C := fun b : Fin n→Bool=>A∩bitCylinder b
      have hm (b) : NullMeasurableSet (C b) fairHaar := meas.inter ((bitCylinder_isClopen b).1.measurableSet.nullMeasurableSet)
      have same (b) : fairHaar (C b)=fairHaar (C a) := by
        let g := rawXor (wordExtension b) (wordExtension a)
        have fin : ∀ i≥n,g i=false := by
          intro i hi
          simp [g,rawXor,wordExtension,not_lt.mpr hi]
        have e : rawXor g ⁻¹' C a=C b := by
          unfold C
          rw [preimage_inter,invariant g ⟨n,fin⟩,flipWord_preimage]
        rw [←e,fair_preimage_raw_flip_null g (hm a)]
      have dj : Pairwise (Disjoint on C) := by
        intro b c h
        apply Set.disjoint_left.mpr
        intro r hb hc
        exact h (funext fun i=>(hb.2 i).symm.trans (hc.2 i))
      have all : (⋃ b,C b)=A := by
        ext r
        constructor
        · intro h
          obtain ⟨b,hb⟩ := mem_iUnion.mp h
          exact hb.1
        · intro hr
          exact mem_iUnion.mpr ⟨fun i=>r i,hr,fun _=>rfl⟩
      have integral : fairHaar A = ((2:ℝ≥0∞)^n) * fairHaar (C a) := by
        rw [←all,measure_iUnion₀ (fun _ _ h=> (dj h).aedisjoint) hm]
        simp only [same,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      rw [Measure.restrict_apply ((bitCylinder_isClopen a).1.measurableSet),
        Measure.smul_apply,smul_eq_mul,inter_comm,show A∩bitCylinder a=C a from rfl,integral]
      simp only [bitCylinder,originalFairPrefix844]
      rw [mul_comm ((2:ℝ≥0∞)^n) _,mul_assoc,ENNReal.mul_inv_cancel
        (pow_ne_zero _ (by simp)) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),mul_one]
    · rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  have e : fairHaar A=fairHaar A*fairHaar A := by
    have h := congrArg (fun μ : Measure Tape=>μ A) equal
    rwa [Measure.restrict_apply_self,Measure.smul_apply,smul_eq_mul] at h
  have er := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_mul] at er
  have eo : (fairHaar A).toReal=0 ∨ (fairHaar A).toReal=1 := by
    have er' : (fairHaar A).toReal*((fairHaar A).toReal-1)=0 := by nlinarith only [er]
    exact (mul_eq_zero.mp er').imp id sub_eq_zero.mp
  exact eo.imp (fun z=>((ENNReal.toReal_eq_zero_iff _).mp z).resolve_right (measure_ne_top _ _))
    (fun z=>(ENNReal.toReal_eq_one_iff _).mp z)

#print axioms finite_flip_zero_one
end
end InvariantsUniversality.Chapter8.UltrafilterRepresentation
