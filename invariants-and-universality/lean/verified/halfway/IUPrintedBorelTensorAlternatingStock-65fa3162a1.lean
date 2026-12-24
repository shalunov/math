module
public import IUPrintedBorelTensorAxisStock
public import JointGroupsGlobalAlternationMultiExact
public import JointGroupsAlternatingBlocksExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

theorem baddBlockAlternation_measurable {A : Type} [AddCommGroup A] [MeasurableSpace A] {n : ℕ}
    (G : MultilinearMap ℤ (fun _ : Fin n=>A) FixedAmbient) (hG : Measurable G) :
    Measurable (multilinearBlockAlternation G) := by
  let f (s : Equiv.Perm (Fin n)) (x : Fin n→Fin n→A) := s.sign • G (fun i=>x (s i) i)
  have m (s : Equiv.Perm (Fin n)) : Measurable (f s) := by
    have rd : Measurable (fun x : Fin n→Fin n→A=>(fun i=>x (s i) i)) :=
      Measurable.of_eval fun i=>(measurable_pi_apply i).comp (measurable_pi_apply (s i))
    exact (zsmul_measurable_of_add_neg fixedAmbient_add fixedAmbient_neg).comp
      (measurable_const.prodMk (hG.comp rd))
  have h := measurable_finset_sum_of_add fixedAmbient_add Finset.univ f (fun s _=>m s)
  convert h using 1
  funext x
  simp only [f,multilinearBlockAlternation,MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply,MultilinearMap.compLinearMap_apply,LinearMap.proj_apply]

abbrev FixedAlternatingInput (n : ℕ) := Fin (n+1)→TensorInput n

theorem baddFixedAlternatingInput (n : ℕ) : BorelAddStructure (FixedAlternatingInput n) :=
  BorelAddStructure.pi fun _=>baddTensorInput n

set_option maxHeartbeats 900000 in
theorem fixed_borel_alternating_tensor {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (hK : Kunen K) (n : ℕ) :
    ∃ F : (FixedAlternatingInput n) [⋀^Fin (n+1)]→ₗ[ℤ] FixedAmbient,Measurable F ∧
      ∀ (A : Type) [AddCommGroup A],#A≤#K→
        ∀ C : A [⋀^Fin (n+1)]→ₗ[ℤ] FixedAmbient,
          ∃ e : A→ₗ[ℤ] FixedAlternatingInput n,Injective e ∧ ∀ x,F (fun i=>e (x i))=C x := by
  let _ : DivisibleBy FixedAmbient ℤ :=
    divisibleByOfSMulRightSurj FixedAmbient ℤ (fun {_} hn x=>divisible_int fixedAmbient_divisible _ hn x)
  obtain ⟨G,mG,hG⟩ := fixed_borel_integral_tensor (K:=K) hk hkc hK n
  refine ⟨multilinearBlockAlternation G,baddBlockAlternation_measurable G mG,?_⟩
  intro A _ hA C
  obtain ⟨t,ht⟩ := divisible_alternation_surjective C
  obtain ⟨l,il,hl⟩ := hG (fun _=>A) (fun _=>hA) t
  let e : A→ₗ[ℤ] FixedAlternatingInput n := LinearMap.pi l
  have ie : Injective e := fun _ _ h=>il 0 (congrFun h 0)
  refine ⟨e,ie,fun x=>?_⟩
  have h := multilinearBlockAlternation_map t G l (LinearMap.id (R:=ℤ) (M:=FixedAmbient)) hl x
  rw [ht] at h
  exact h

#print axioms fixed_borel_alternating_tensor

end
end InvariantsUniversality.BorelTensors
