module
public import IUPrintedBorelTensorFamilyStock
public import IUPrintedBorelTensorConcreteStock
public import JointGroupsAlternatingBlocksExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section
universe u v w

structure ConcreteBorelFamily {I : Type v} {O : Type w} {J : Type u}
    (n : J→ℕ) (src : ∀ j,Fin (n j+1)→I) (out : J→O) where
  input : I→Type (max u v w)
  output : O→Type (max u v w)
  inputAdd : ∀ i,AddCommGroup (input i)
  outputAdd : ∀ i,AddCommGroup (output i)
  inputMeas : ∀ i,MeasurableSpace (input i)
  outputMeas : ∀ i,MeasurableSpace (output i)
  inputBorel : let _ := inputAdd; let _ := inputMeas; ∀ i,BorelAddStructure (input i)
  outputBorel : let _ := outputAdd; let _ := outputMeas; ∀ i,BorelAddStructure (output i)
  eval : let _ := inputAdd; let _ := outputAdd
    ∀ j,MultilinearMap ℤ (fun k=>input (src j k)) (output (out j))
  evalMeas : let _ := inputAdd; let _ := outputAdd; let _ := inputMeas; let _ := outputMeas
    ∀ j,Measurable (eval j)

attribute [instance] ConcreteBorelFamily.inputAdd ConcreteBorelFamily.outputAdd
  ConcreteBorelFamily.inputMeas ConcreteBorelFamily.outputMeas

def ConcreteBorelFamily.Universal {I : Type v} {O : Type w} {J : Type u}
    {n : J→ℕ} {src : ∀ j,Fin (n j+1)→I} {out : J→O}
    (K : Type) (B : ConcreteBorelFamily n src out) : Prop :=
    ∀ (A : I→Type) (D : O→Type) [∀ i,AddCommGroup (A i)] [∀ z,AddCommGroup (D z)],
      (∀ i,#(A i)≤#K)→(∀ z,#(D z)≤#K)→
      ∀ F : ∀ j,MultilinearMap ℤ (fun k=>A (src j k)) (D (out j)),
        ∃ (l : ∀ i,A i→ₗ[ℤ] B.input i) (e : ∀ z,D z→ₗ[ℤ] B.output z),
          (∀ i,Injective (l i)) ∧ (∀ z,Injective (e z)) ∧
          ∀ j x,B.eval j (fun k=>l (src j k) (x k))=e (out j) (F j x)

theorem actual_borel_family_universal {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (hK : Kunen K) {I : Type} {O : Type} {J : Type} [Countable J]
    (n : J→ℕ) (src : ∀ j,Fin (n j+1)→I) (out : J→O) :
    ∃ B : ConcreteBorelFamily n src out,B.Universal K := by
  obtain ⟨F,mF,hF⟩ := fixed_borel_shared_tensor_family hk hkc hK n src out
  let B : ConcreteBorelFamily n src out :=
    ⟨fun _=>FixedFamilyInput n,fun _=>FixedAmbient,fun _=>inferInstance,fun _=>inferInstance,
      fun _=>inferInstance,fun _=>inferInstance,fun _=>baddFixedFamilyInput n,fun _=>baddFixedAmbient,F,mF⟩
  exact ⟨B,hF⟩

def ConcreteBorelFamily.operation {I O J : Type} {n : J→ℕ}
    {src : ∀ j,Fin (n j+1)→I} {out : J→O} (B : ConcreteBorelFamily n src out) (j : J) :
    ConcreteBorelTensor (n j+1) :=
  ⟨fun k=>B.input (src j k),B.output (out j),fun k=>B.inputAdd (src j k),B.outputAdd (out j),
    fun k=>B.inputMeas (src j k),B.outputMeas (out j),
    fun k=>(B.inputBorel (src j k)).std,(B.outputBorel (out j)).std,
    fun k=>(B.inputBorel (src j k)).add,fun k=>(B.inputBorel (src j k)).neg,
    (B.outputBorel (out j)).add,(B.outputBorel (out j)).neg,B.eval j,B.evalMeas j⟩

theorem concreteBorelFamily_operation_universal {K I O J : Type} (hk : ℵ₀≤#K)
    {n : J→ℕ} {src : ∀ j,Fin (n j+1)→I} {out : J→O} (B : ConcreteBorelFamily n src out)
    (uB : B.Universal K) (j : J) : (B.operation j).Universal K := by
  intro A _ D _ hA hD t
  let V := ∀ i,A i
  have hV := finite_group_product_card hk hA
  let ins (i : Fin (n j+1)) : A i→ₗ[ℤ] V := LinearMap.single ℤ A i
  let f : MultilinearMap ℤ (fun _ : Fin (n j+1)=>V) D := t.compLinearMap (fun i=>LinearMap.proj i)
  let G (z : J) : MultilinearMap ℤ (fun _ : Fin (n z+1)=>V) D :=
    if h : z=j then h.symm ▸ f else 0
  obtain ⟨l,e,il,ie,read⟩ := uB (fun _=>V) (fun _=>D) (fun _=>hV) (fun _=>hD) G
  let X (i : Fin (n j+1)) := (l (src j i)).comp (ins i)
  have iX (i : Fin (n j+1)) : Injective (X i) := by
    apply (il (src j i)).comp
    intro x y eq
    have eq' : Pi.single i x i=Pi.single i y i := congrFun eq i
    simpa only [Pi.single_eq_same] using eq'
  refine ⟨X,e (out j),iX,ie (out j),fun x=>?_⟩
  have g : G j (fun i=>ins i (x i))=t x := by
    simp only [G,dite_eq_left rfl]
    change t (fun i=>Pi.single i (x i) i)=t x
    simp only [Pi.single_eq_same]
  exact (read j (fun i=>ins i (x i))).trans (congrArg (e (out j)) g)

theorem printed_borel_equivalence_shared_family {K I O J : Type} [Countable J]
    (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (n : J→ℕ) (src : ∀ j,Fin (n j+1)→I) (out : J→O)
    (j₀ : J) (_hLargest : ∀ j,n j≤n j₀) (h₂ : 2≤n j₀+1) :
    Kunen K ↔ ∃ B : ConcreteBorelFamily n src out,B.Universal K := by
  constructor
  · exact fun hK=>actual_borel_family_universal hk hkc hK n src out
  · rintro ⟨B,hB⟩
    exact actual_borel_tensor_implies_kunen hk h₂ (B.operation j₀) (concreteBorelFamily_operation_universal hk B hB j₀)

#print axioms printed_borel_equivalence_shared_family

end
end InvariantsUniversality.BorelTensors
