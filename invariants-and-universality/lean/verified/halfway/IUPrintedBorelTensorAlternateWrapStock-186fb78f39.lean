module
public import IUPrintedBorelTensorAlternatingStock
public import IUPrintedBorelTensorConcreteStock
public import JointGroupsAlternatingBlocksExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

/-- An alternating host really has one input sort and a single
embedding for that sort, not independent embeddings per argument. -/
structure ConcreteBorelAlternating (r : ℕ) where
  input : Type
  out : Type
  inputAdd : AddCommGroup input
  outAdd : AddCommGroup out
  inputMeas : MeasurableSpace input
  outMeas : MeasurableSpace out
  inputBorel : let _ := inputAdd; let _ := inputMeas; BorelAddStructure input
  outBorel : let _ := outAdd; let _ := outMeas; BorelAddStructure out
  eval : let _ := inputAdd; let _ := outAdd; input [⋀^Fin r]→ₗ[ℤ] out
  evalMeas : let _ := inputAdd; let _ := outAdd; let _ := inputMeas; let _ := outMeas; Measurable eval

attribute [instance] ConcreteBorelAlternating.inputAdd ConcreteBorelAlternating.outAdd
  ConcreteBorelAlternating.inputMeas ConcreteBorelAlternating.outMeas

def ConcreteBorelAlternating.Universal {r : ℕ} (K : Type) (B : ConcreteBorelAlternating r) : Prop :=
  ∀ (A D : Type) [AddCommGroup A] [AddCommGroup D],#A≤#K→#D≤#K→
    ∀ t : A [⋀^Fin r]→ₗ[ℤ] D,
      ∃ (f : A→ₗ[ℤ] B.input) (g : D→ₗ[ℤ] B.out),Injective f ∧ Injective g ∧
        ∀ x,B.eval (fun i=>f (x i))=g (t x)

def ConcreteBorelAlternating.toTensor {r : ℕ} (B : ConcreteBorelAlternating r) :
    ConcreteBorelTensor r :=
  ⟨fun _=>B.input,B.out,fun _=>B.inputAdd,B.outAdd,fun _=>B.inputMeas,B.outMeas,
    fun _=>B.inputBorel.std,B.outBorel.std,fun _=>B.inputBorel.add,fun _=>B.inputBorel.neg,
    B.outBorel.add,B.outBorel.neg,B.eval.toMultilinearMap,B.evalMeas⟩

theorem actual_borel_alternating_universal {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (hK : Kunen K) (n : ℕ) :
    ∃ B : ConcreteBorelAlternating (n+1),B.Universal K := by
  obtain ⟨F,mF,hF⟩ := fixed_borel_alternating_tensor (K:=K) hk hkc hK n
  let B : ConcreteBorelAlternating (n+1) :=
    ⟨FixedAlternatingInput n,FixedAmbient,inferInstance,inferInstance,inferInstance,inferInstance,
      baddFixedAlternatingInput n,baddFixedAmbient,F,mF⟩
  refine ⟨B,fun A D _ _ hA hD t=>?_⟩
  obtain ⟨g,ig⟩ := fixedAmbient_embedding D (hD.trans hkc)
  obtain ⟨f,ifi,h⟩ := hF A hA (g.toIntLinearMap.compAlternatingMap t)
  exact ⟨f,g.toIntLinearMap,ifi,ig,h⟩

theorem concreteBorelAlternating_universal_toTensor {r : ℕ} {K : Type} (hk : ℵ₀≤#K)
    (B : ConcreteBorelAlternating r) (hB : B.Universal K) :
    B.toTensor.Universal K := by
  intro A _ D _ hA hD t
  obtain ⟨f,g,hf,hg,h⟩ := hB (∀ i,A i) D (finite_group_product_card hk hA) hD
    (multilinearBlockAlternation t)
  let L (i : Fin r) := f.comp (LinearMap.single ℤ A i)
  have iL (i : Fin r) : Injective (L i) := by
    apply hf.comp
    intro x y eq
    simpa only [LinearMap.single_apply,Pi.single_eq_same] using congrFun eq i
  refine ⟨L,g,iL,hg,fun x=>?_⟩
  change B.eval (fun i=>f (LinearMap.single ℤ A i (x i)))=g (t x)
  rw [h,multilinearBlockAlternation_on_axes]

theorem printed_borel_equivalence_alternating {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (r : ℕ) (hr : 2≤r) :
    Kunen K ↔ ∃ B : ConcreteBorelAlternating r,B.Universal K := by
  constructor
  · intro hK
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    exact actual_borel_alternating_universal hk hkc hK n
  · rintro ⟨B,hB⟩
    exact actual_borel_tensor_implies_kunen hk hr B.toTensor (concreteBorelAlternating_universal_toTensor hk B hB)

#print axioms printed_borel_equivalence_alternating

end
end InvariantsUniversality.BorelTensors
