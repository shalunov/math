module
public import IUPrintedBorelTensorAxisStock

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section
universe u v w

abbrev FixedFamilyInput {J : Type u} (n : J→ℕ) :=
  (∀ j,Fin (n j+1)→TensorInput (n j))×FixedAmbient

theorem baddFixedFamilyInput {J : Type u} [Countable J] (n : J→ℕ) :
    BorelAddStructure (FixedFamilyInput n) :=
  (BorelAddStructure.pi fun j=>BorelAddStructure.pi fun _=>baddTensorInput (n j)).prod baddFixedAmbient

def bFamilyProjection {J : Type u} (n : J→ℕ) (j : J) (k : Fin (n j+1)) :
    FixedFamilyInput n→ₗ[ℤ] TensorInput (n j) :=
  (AddMonoidHom.mk' (fun p : FixedFamilyInput n=>p.1 j k) (fun _ _=>rfl)).toIntLinearMap

theorem bFamilyProjection_measurable {J : Type u} [Countable J] (n : J→ℕ) (j : J) (k : Fin (n j+1)) :
    Measurable (bFamilyProjection n j k) := by
  change Measurable (fun p : FixedFamilyInput n=>p.1 j k)
  exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)

abbrev FixedFamilyMultilinear {J : Type u} (n : J→ℕ) (j : J) :=
  @MultilinearMap ℤ (Fin (n j+1)) (fun _=>FixedFamilyInput n) FixedAmbient
    inferInstance (fun _=>inferInstance) inferInstance (fun _=>inferInstance) inferInstance

set_option maxHeartbeats 1150000 in
/-- The input and output sort pools are separate. This covers any
shared or repeated inputs and any shared outputs, but no output may
feed an input. Arity is (n_j+1); the positive-arity unary case is
included. No uniform bound on finite arities is needed for this upper. -/
theorem fixed_borel_shared_tensor_family {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (hK : Kunen K) {I : Type v} {O : Type w} {J : Type u} [Countable J]
    (n : J→ℕ) (src : ∀ j,Fin (n j+1)→I) (out : J→O) :
    ∃ F : ∀ j,FixedFamilyMultilinear n j,
      (∀ j,Measurable (F j)) ∧
      ∀ (A : I→Type) (B : O→Type) [∀ i,AddCommGroup (A i)] [∀ z,AddCommGroup (B z)],
        (∀ i,#(A i)≤#K)→(∀ z,#(B z)≤#K)→
        ∀ G : ∀ j,MultilinearMap ℤ (fun k=>A (src j k)) (B (out j)),
        ∃ (l : ∀ i,A i→ₗ[ℤ] FixedFamilyInput n) (e : ∀ z,B z→ₗ[ℤ] FixedAmbient),
          (∀ i,Injective (l i)) ∧ (∀ z,Injective (e z)) ∧
          ∀ j x,F j (fun k=>l (src j k) (x k))=e (out j) (G j x) := by
  choose T mT vT using fun j=>fixed_borel_integral_tensor (K:=K) hk hkc hK (n j)
  let F (j : J) : FixedFamilyMultilinear n j :=
    @MultilinearMap.compLinearMap ℤ (Fin (n j+1)) (fun _=>FixedFamilyInput n) (fun _=>TensorInput (n j))
      FixedAmbient inferInstance (fun _=>inferInstance) inferInstance (fun _=>inferInstance) inferInstance
      (fun _=>inferInstance) (fun _=>inferInstance) (T j) (bFamilyProjection n j)
  have mF (j : J) : Measurable (F j) := by
    change Measurable (fun p : Fin (n j+1)→FixedFamilyInput n=>T j (fun k=>bFamilyProjection n j k (p k)))
    have m : Measurable (fun p : Fin (n j+1)→FixedFamilyInput n=>(fun k=>bFamilyProjection n j k (p k))) :=
      Measurable.of_eval fun k=>(bFamilyProjection_measurable n j k).comp (measurable_pi_apply k)
    exact (mT j).comp m
  refine ⟨F,mF,?_⟩
  intro A B _ _ hA hB G
  choose eo ioe using fun z=>fixedAmbient_embedding (B z) ((hB z).trans hkc)
  choose ea iea hea using fun j=>vT j (fun k=>A (src j k)) (fun k=>hA (src j k))
    ((eo (out j)).toIntLinearMap.compMultilinearMap (G j))
  choose lazy ilazy using fun i=>fixedAmbient_embedding (A i) ((hA i).trans hkc)
  let cell (i : I) (j : J) (k : Fin (n j+1)) : A i→ₗ[ℤ] TensorInput (n j) :=
    if h : i=src j k then h.symm ▸ ea j k else 0
  let L (i : I) : A i→ₗ[ℤ] FixedFamilyInput n :=
    (LinearMap.pi fun j=>LinearMap.pi fun k=>cell i j k).prod (lazy i).toIntLinearMap
  refine ⟨L,fun z=>(eo z).toIntLinearMap,fun i _ _ h=>ilazy i (congrArg Prod.snd h),ioe,?_⟩
  intro j x
  have eq (k : Fin (n j+1)) : bFamilyProjection n j k (L (src j k) (x k))=ea j k (x k) := by
    change cell (src j k) j k (x k)=_
    simp [cell]
  change T j (fun k=>bFamilyProjection n j k (L (src j k) (x k)))=_
  rw [funext eq]
  exact hea j x

#print axioms fixed_borel_shared_tensor_family

end
end InvariantsUniversality.BorelTensors
