module
public import ActualCyclicAxesExact
public import FiniteBorelPaletteReaderExact
public import CoordinateLiteralPrimeBasisExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators Coordinates LevelDivision.Code LevelDivision Cardinal
open Function Set MeasureTheory Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
noncomputable section

abbrev PositiveNat := {n : ℕ // 0 < n}

scoped instance primeNat_measurableSpace : MeasurableSpace PrimeNat := ⊤
scoped instance primeNat_discrete : DiscreteMeasurableSpace PrimeNat := inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)
scoped instance positiveNat_measurableSpace : MeasurableSpace PositiveNat := ⊤
scoped instance positiveNat_discrete : DiscreteMeasurableSpace PositiveNat := inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)

theorem packPair_joint_measurable : Measurable (fun z : Cantor×Cantor => packPair z.1 z.2) := by
  apply cantorJoin_measurable.comp
  refine Measurable.of_eval (fun n => ?_)
  by_cases h : n=0
  · simpa only [h,ite_true] using (measurable_fst : Measurable (Prod.fst : Cantor×Cantor → Cantor))
  · simpa only [h,ite_false] using (measurable_snd : Measurable (Prod.snd : Cantor×Cantor → Cantor))

def natStamp (n : ℕ) : Cantor := fun k => decide (k=n)

theorem natStamp_injective : Injective natStamp := by
  intro a b e
  have h := congrFun e a
  simpa [natStamp] using h.symm

def primeTagStamp (p : PrimeNat × PositiveNat) : Cantor :=
  natStamp (Encodable.encode p)

theorem primeTagStamp_injective : Injective primeTagStamp :=
  natStamp_injective.comp Encodable.encode_injective

def bIndexStamp (x : BIndex CantorLex) : CantorLex :=
  toLex (packPair (primeTagStamp (x.1,x.2.1)) (ofLex x.2.2))

theorem bIndexStamp_injective : Injective bIndexStamp := by
  intro x y h
  have h' := (toLex : Cantor ≃ CantorLex).injective h
  have e₁ := congrArg (fun z => cantorRow z 0) h'
  have e₂ := congrArg (fun z => cantorRow z 1) h'
  rw [packPair_zero,packPair_zero] at e₁
  rw [packPair_one,packPair_one] at e₂
  have et := primeTagStamp_injective e₁
  exact Prod.ext (congrArg (fun z : PrimeNat×PositiveNat => z.1) et)
    (Prod.ext (congrArg (fun z : PrimeNat×PositiveNat => z.2) et)
      ((ofLex : CantorLex ≃ Cantor).injective e₂))

scoped instance bIndexLinearOrder : LinearOrder (BIndex CantorLex) :=
  LinearOrder.lift' bIndexStamp bIndexStamp_injective

scoped instance bIndexInhabited : Inhabited (BIndex CantorLex) :=
  ⟨(⟨2,by decide⟩,⟨1,Nat.one_pos⟩,default)⟩

theorem bIndexStamp_measurable : Measurable bIndexStamp := by
  have ht : Measurable (fun x : BIndex CantorLex => primeTagStamp (x.1,x.2.1)) :=
    (measurable_of_countable primeTagStamp).comp (measurable_fst.prodMk measurable_snd.fst)
  have hX : Measurable (fun x : BIndex CantorLex => ofLex x.2.2) :=
    (comap_measurable (ofLex : CantorLex → Cantor)).comp measurable_snd.snd
  exact measurable_comap_iff.mpr (packPair_joint_measurable.comp (ht.prodMk hX))

theorem bIndex_measurable_lt :
    MeasurableSet {q : BIndex CantorLex × BIndex CantorLex |
      @LT.lt _ bIndexLinearOrder.toLT q.1 q.2} := by
  change MeasurableSet {q : BIndex CantorLex × BIndex CantorLex | bIndexStamp q.1 < bIndexStamp q.2}
  exact ((bIndexStamp_measurable.comp measurable_fst).prodMk
    (bIndexStamp_measurable.comp measurable_snd)) cantorLex_measurable_lt

theorem BOrder_pos (x : BIndex CantorLex) : 0 < BOrder x := Nat.pow_pos x.1.property.pos
theorem BOrder_measurable : Measurable (BOrder : BIndex CantorLex → ℕ) :=
  (measurable_of_countable (fun z : PrimeNat × PositiveNat => z.1.val ^ z.2.val)).comp
    (measurable_fst.prodMk measurable_snd.fst)

abbrev CyclicTorsionHost := modularTorsion (B CantorLex)

theorem cyclicTorsionHost_standard : StandardBorelSpace CyclicTorsionHost := by
  exact cyclicCompletion_torsion_standardBorel bIndex_measurable_lt BOrder BOrder_measurable

theorem cyclicTorsionHost_add : Measurable (fun z : CyclicTorsionHost×CyclicTorsionHost => z.1+z.2) := by
  exact cyclicTorsion_add bIndex_measurable_lt BOrder BOrder_measurable

theorem cyclicTorsionHost_neg : Measurable (fun x : CyclicTorsionHost => -x) := by
  exact cyclicTorsion_neg bIndex_measurable_lt BOrder BOrder_measurable

def AxisLabels : Bool → Type
  | false => CantorLex
  | true => BIndex CantorLex

def AxisHost : Bool → Type
  | false => FactorialCompletion CantorLex
  | true => CyclicTorsionHost

def AxisTag : Bool → Type
  | false => PUnit
  | true => PrimeNat × PositiveNat

scoped instance axisLabels_measurable : (b : Bool) → MeasurableSpace (AxisLabels b)
  | false => (inferInstance : MeasurableSpace CantorLex)
  | true => (inferInstance : MeasurableSpace (BIndex CantorLex))
scoped instance axisHost_measurable : (b : Bool) → MeasurableSpace (AxisHost b)
  | false => (inferInstance : MeasurableSpace (FactorialCompletion CantorLex))
  | true => (inferInstance : MeasurableSpace CyclicTorsionHost)
scoped instance axisHost_group : (b : Bool) → AddCommGroup (AxisHost b)
  | false => (inferInstance : AddCommGroup (FactorialCompletion CantorLex))
  | true => (inferInstance : AddCommGroup CyclicTorsionHost)
scoped instance axisTag_measurable : (b : Bool) → MeasurableSpace (AxisTag b)
  | false => (inferInstance : MeasurableSpace PUnit)
  | true => (inferInstance : MeasurableSpace (PrimeNat×PositiveNat))

def axisTagOrder : (b : Bool) → AxisTag b → ℕ
  | false, _ => 0
  | true, v => v.1.val ^ v.2.val

def axisLabelOrder : (b : Bool) → AxisLabels b → ℕ
  | false, _ => 0
  | true, v => BOrder v

def axisLabelPack : (b : Bool) → AxisTag b × Cantor → AxisLabels b
  | false, (_, x) => toLex x
  | true, ((p, a), x) => (p, a, toLex x)

def axisLabelRead : (b : Bool) → AxisLabels b → AxisTag b × Cantor
  | false, x => (PUnit.unit, ofLex x)
  | true, (p, a, x) => ((p,a),ofLex x)

theorem axisLabelRead_pack (b : Bool) (p : AxisTag b × Cantor) :
    axisLabelRead b (axisLabelPack b p) = p := by
  cases b
  · obtain ⟨⟨⟩,x⟩ := p
    rfl
  · rfl

theorem axisLabel_pack_read (b : Bool) (x : AxisLabels b) :
    axisLabelPack b (axisLabelRead b x) = x := by cases b <;> rfl

theorem axisLabelRead_measurable (b : Bool) : Measurable (axisLabelRead b) := by
  cases b
  · exact measurable_const.prodMk (comap_measurable (ofLex : CantorLex → Cantor))
  · exact (measurable_fst.prodMk measurable_snd.fst).prodMk
      ((comap_measurable (ofLex : CantorLex → Cantor)).comp measurable_snd.snd)

theorem axisLabelOrder_read (b : Bool) (x : AxisLabels b) :
    axisTagOrder b (axisLabelRead b x).1 = axisLabelOrder b x := by
  cases b <;> rfl

theorem axisTagOrder_measurable (b : Bool) : Measurable (axisTagOrder b) := by
  cases b
  · exact measurable_const
  · exact measurable_of_countable (fun z : PrimeNat×PositiveNat => z.1.val ^ z.2.val)

def actualAxisRecords : (b : Bool) → CyclicAxisRecords (axisLabelOrder b) (AxisHost b)
  | false => freeAxisRecords (X:=CantorLex) cantorLex_measurable_lt
  | true => torsionAxisRecords (X:=BIndex CantorLex) bIndex_measurable_lt BOrder BOrder_pos BOrder_measurable

theorem actualAxisRecords_torsion : (actualAxisRecords true).TorsionWitness := by
  exact torsionAxisRecords_witness bIndex_measurable_lt BOrder BOrder_pos BOrder_measurable

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.actualAxisRecords_torsion
