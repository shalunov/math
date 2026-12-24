module
public import IUPrintedBorelTensorRectangleStock
public import IUPrintedBorelTensorGroupLowerStock
public import JointGroupsMultiCyclicExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal DirectSum Coordinates LevelDivision.Code LevelDivision SuccessiveRoots
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

/-- Ordered input sorts and a separate output sort; all algebra maps
on the Borel host are jointly measurable, guests remain abstract. -/
structure ConcreteBorelTensor (r : ℕ) where
  axis : Fin r→Type
  out : Type
  axisAdd : ∀ i,AddCommGroup (axis i)
  outAdd : AddCommGroup out
  axisMeas : ∀ i,MeasurableSpace (axis i)
  outMeas : MeasurableSpace out
  axisBorel : ∀ i,@StandardBorelSpace (axis i) (axisMeas i)
  outBorel : @StandardBorelSpace out outMeas
  axisAddMeas : ∀ i,let _ := axisAdd i; let _ := axisMeas i
    Measurable (fun p : axis i×axis i=>p.1+p.2)
  axisNegMeas : ∀ i,let _ := axisAdd i; let _ := axisMeas i
    Measurable (fun p : axis i=>-p)
  outAddMeas : let _ := outAdd; let _ := outMeas
    Measurable (fun p : out×out=>p.1+p.2)
  outNegMeas : let _ := outAdd; let _ := outMeas
    Measurable (fun p : out=>-p)
  eval : let _ := axisAdd; let _ := outAdd; MultilinearMap ℤ axis out
  evalMeas : let _ := axisAdd; let _ := outAdd; let _ := axisMeas; let _ := outMeas
    Measurable eval

attribute [instance] ConcreteBorelTensor.axisAdd ConcreteBorelTensor.outAdd
  ConcreteBorelTensor.axisMeas ConcreteBorelTensor.outMeas ConcreteBorelTensor.axisBorel ConcreteBorelTensor.outBorel

def ConcreteBorelTensor.Universal (K : Type) {r : ℕ} (T : ConcreteBorelTensor r) : Prop :=
  ∀ (A : Fin r→Type) [∀ i,AddCommGroup (A i)] (D : Type) [AddCommGroup D],
     (∀ i,#(A i)≤#K)→#D≤#K→∀ F : MultilinearMap ℤ A D,
       ∃ (input : ∀ i,A i→ₗ[ℤ] T.axis i) (out : D→ₗ[ℤ] T.out),
         (∀ i,Injective (input i)) ∧ Injective out ∧
         ∀ x,T.eval (fun i=>input i (x i))=out (F x)

theorem actual_borel_tensor_universal {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (hK : Kunen K) (n : ℕ) :
    ∃ T : ConcreteBorelTensor (n+1),T.Universal K := by
  obtain ⟨F,mF,hF⟩ := fixed_borel_integral_tensor (K:=K) hk hkc hK n
  let C := baddTensorInput n
  let D := baddFixedAmbient
  let T : ConcreteBorelTensor (n+1) :=
    ⟨fun _=>TensorInput n,FixedAmbient,fun _=>inferInstance,inferInstance,
      fun _=>inferInstance,inferInstance,fun _=>C.std,D.std,fun _=>C.add,fun _=>C.neg,D.add,D.neg,F,mF⟩
  refine ⟨T,fun A _ E _ hA hE G=>?_⟩
  obtain ⟨v,iv⟩ := fixedAmbient_embedding E (hE.trans hkc)
  obtain ⟨u,iu,hu⟩ := hF A hA (v.toIntLinearMap.compMultilinearMap G)
  exact ⟨u,v.toIntLinearMap,iu,iv,hu⟩

theorem bTensorTwoUpdates_measurable {r : ℕ} (B : ConcreteBorelTensor r)
    (z : ∀ i,B.axis i) (i j : Fin r) :
    Measurable (fun p : B.axis i×B.axis j=>Function.update (Function.update z i p.1) j p.2) := by
  apply Measurable.of_eval
  intro k
  by_cases h : k=j
  · subst k
    simpa only [Function.update_self] using (measurable_snd : Measurable (Prod.snd : B.axis i×B.axis j→B.axis j))
  · simp only [Function.update_of_ne h]
    by_cases h' : k=i
    · subst k
      simpa only [Function.update_self] using (measurable_fst : Measurable (Prod.fst : B.axis i×B.axis j→B.axis i))
    · simp only [Function.update_of_ne h']
      exact measurable_const

theorem actual_borel_tensor_implies_kunen {K : Type} (hk : ℵ₀≤#K) {r : ℕ} (hr : 2≤r)
    (B : ConcreteBorelTensor r) (U : B.Universal K) :
    Kunen K := by
  intro D
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have ij : i≠j := fun h=>Nat.zero_ne_one (congrArg Fin.val h)
  let g (x : Fin r→K) : ℤ := if (x i,x j)∈D then 1 else 0
  let A := ⨁ _ : K,IntCyclic 0
  obtain ⟨F,hF⟩ := finite_multicyclic_extend (D:=ℤ) r (fun _=>K) (fun _ _=>0) g (by simp)
  have hA : #A≤#K := cyclicSum_card_le (fun _=>0) hk le_rfl
  obtain ⟨f,h,_,ih,read⟩ := U (fun _=>A) ℤ (fun _=>hA) (by simpa using hk) F
  let _ : Infinite K := Cardinal.infinite_iff.2 hk
  let k₀ : K := Classical.choice inferInstance
  let d (k : K) : A := DirectSum.of _ k (intCyclicOne 0)
  let x₀ (k : Fin r) : B.axis k := f k (d k₀)
  let P (x : K) := f i (d x)
  let Q (y : K) := f j (d y)
  let test : Set (B.axis i×B.axis j) :=
    {p | B.eval (Function.update (Function.update x₀ i p.1) j p.2) ≠ 0}
  have mt : MeasurableSet test :=
    (B.evalMeas.comp (bTensorTwoUpdates_measurable B x₀ i j)) (measurableSet_singleton 0).compl
  have eq : D={z : K×K | (P z.1,Q z.2)∈test} := by
    ext z
    let s : Fin r→K := Function.update (Function.update (fun _=>k₀) i z.1) j z.2
    have si : s i=z.1 := by simp [s,Function.update_of_ne ij]
    have sj : s j=z.2 := by simp [s]
    have hU : (fun k=>f k (d (s k)))=Function.update (Function.update x₀ i (P z.1)) j (Q z.2) := by
      funext k
      by_cases e : k=j
      · subst k; simp [sj,Q]
      · simp only [Function.update_of_ne e]
        by_cases e' : k=i
        · subst k; simp [si,P]
        · simp only [s,Function.update_of_ne e,Function.update_of_ne e']; rfl
    have h' : B.eval (fun k=>f k (d (s k)))=h (g s) := by rw [read]; exact congrArg h (hF s)
    change z∈D ↔ B.eval (Function.update (Function.update x₀ i (P z.1)) j (Q z.2))≠0
    rw [←hU,h']
    change z∈D ↔ h (if (s i,s j)∈D then 1 else 0)≠0
    rw [si,sj]
    have nz : h (1 : ℤ)≠0 := fun h₀=>Int.one_ne_zero (ih (h₀.trans (map_zero h).symm))
    rcases z with ⟨x,y⟩
    by_cases hz : (x,y)∈D <;> simp [hz,nz]
  rw [eq]
  exact bRectPullback mt P Q

#print axioms actual_borel_tensor_universal
#print axioms actual_borel_tensor_implies_kunen

end
end InvariantsUniversality.BorelTensors
