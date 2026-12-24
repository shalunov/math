module
public import MixedCyclicAxesExact
public import FixedAmbientDivisibleExact
public import ModulusRecordedCurryExact
public import SuccessiveRootsExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped SuccessiveRoots Classical Coordinates LevelDivision.Code LevelDivision BigOperators Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

abbrev UAxis := CyclicTorsionHost
abbrev RAxis := FactorialCompletion CantorLex
scoped instance uAxis_standardBorel : StandardBorelSpace UAxis := cyclicTorsionHost_standard
abbrev URAxis := UAxis × RAxis
abbrev HurAxis := H UAxis × RAxis

def axisProject : (b : Bool) → URAxis →ₗ[ℤ] AxisHost b
  | false => LinearMap.snd ℤ UAxis RAxis
  | true => LinearMap.fst ℤ UAxis RAxis

def axisUSlot : (b : Bool) → AxisHost b → UAxis
  | false, _ => 0
  | true, x => x

def axisRSlot : (b : Bool) → AxisHost b → RAxis
  | false, x => x
  | true, _ => 0

def axisLift : (b : Bool) → AxisHost b →ₗ[ℤ] HurAxis
  | false => LinearMap.inr ℤ (H UAxis) RAxis
  | true => (LinearMap.inl ℤ (H UAxis) RAxis).comp (baseEmbed UAxis).toIntLinearMap

theorem axisLift_first (b : Bool) (x : AxisHost b) :
    (axisLift b x).1 = baseEmbed UAxis (axisUSlot b x) := by
  cases b
  · change 0 = baseEmbed UAxis 0
    exact (map_zero _).symm
  · rfl

theorem axisLift_second (b : Bool) (x : AxisHost b) :
    (axisLift b x).2 = axisRSlot b x := by cases b <;> rfl

theorem axisProject_first (b : Bool) (h : b=true) (x : AxisHost b) :
    axisProject b (axisUSlot b x,0) = x := by cases b; contradiction; rfl

theorem axisProject_second (b : Bool) (h : b=false) (x : AxisHost b) :
    axisProject b (0,axisRSlot b x) = x := by cases b; rfl; contradiction

theorem axisProject_measurable (b : Bool) : Measurable (axisProject b) := by
  cases b
  · exact measurable_snd
  · exact measurable_fst

theorem axisProject_order (b : Bool) (x : URAxis) :
    (actualAxisRecords b).order (axisProject b x) =
      if b then (actualAxisRecords true).order x.1 else 1 := by cases b <;> rfl

theorem axisProject_free_zero (x : URAxis) (m : ℕ) (hm : 0 < m)
    (h : reduce CantorLex m hm x.2 = 0) :
    (actualAxisRecords false).trunc m (axisProject false x) = 0 := by
  change cyclicPack (fun _ : CantorLex => 0)
    (pack ((freeAxisRecords cantorLex_measurable_lt).record m x.2)) = 0
  simp only [freeAxisRecords,dite_eq_left hm,pack_canonicalCode,freeTruncation,h,
    Finsupp.mapRange_zero,map_zero]

theorem axisProject_free_zero_at (b : Bool) (hb : b=false) (x : URAxis) (m : ℕ) (hm : 0 < m)
    (h : reduce CantorLex m hm x.2 = 0) :
    (actualAxisRecords b).trunc m (axisProject b x) = 0 := by
  subst b
  exact axisProject_free_zero x m hm h

theorem fixed_multi_root_extension {r : ℕ} (J : Finset (Fin r)) (hJ : 0 < J.card)
    (F : MultilinearMap ℤ (fun i : Fin r => AxisHost (decide (i∈J))) (TorsionValues CantorLex))
    (hF : Measurable F)
    (hK : ∀ x m, 0 < m → (∀ i, (actualAxisRecords (decide (i∈J))).order (x i) ∣ m) →
      m • F x = 0)
    (hZ : ∀ x m, 0 < m → (∀ i, (actualAxisRecords (decide (i∈J))).order (x i) ∣ m) →
      ∀ i, (actualAxisRecords (decide (i∈J))).trunc m (x i)=0 → F x=0) :
    ∃ G : MultilinearMap ℤ (fun _ : Fin r => HurAxis) (TorsionValues CantorLex),
      Measurable G ∧
      ∀ x, G (fun i => axisLift (decide (i∈J)) (x i)) = F x := by
  let j := J.card
  let s := (Jᶜ).card
  let e : Fin j ⊕ Fin s ≃ Fin r := finSumEquivOfFinset (s:=J) rfl rfl
  let U := UAxis
  let R := RAxis
  let Y := URAxis
  let W := HurAxis
  let D := TorsionValues CantorLex
  let b (i : Fin r) := decide (i∈J)
  let t (x : Fin j → U) (y : Fin s → R) (i : Fin r) : Y :=
    Sum.elim (fun k => (x k,0)) (fun k => (0,y k)) (e.symm i)
  have hL (i : Fin j) : e (Sum.inl i) ∈ J := by
    change finSumEquivOfFinset (s:=J) rfl rfl (Sum.inl i) ∈ J
    rw [finSumEquivOfFinset_inl]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hR (i : Fin s) : e (Sum.inr i) ∉ J := by
    change finSumEquivOfFinset (s:=J) rfl rfl (Sum.inr i) ∉ J
    rw [finSumEquivOfFinset_inr]
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)
  let P := F.compLinearMap (fun i => axisProject (b i))
  let S := MultilinearMap.curryFinFinset ℤ D Y (s:=J) rfl rfl P
  let includeU (i : Fin j) := LinearMap.inl ℤ U R
  let includeR (i : Fin s) := LinearMap.inr ℤ U R
  let C : Table U j (CompletionForm CantorLex s) :=
    (MultilinearMap.compLinearMapₗ includeR).compMultilinearMap (S.compLinearMap includeU)
  have heval (x : Fin j → U) (y : Fin s → R) :
      C x y = F (fun i => axisProject (b i) (t x y i)) := rfl
  let m (x : Fin j → U) := ∏ i, (actualAxisRecords true).order (x i)
  have hm : Measurable (m : (Fin j → U) → ℕ) := by
    apply measurable_countable_finset_prod
    exact fun i _ => ((actualAxisRecords true).meas_order.comp (measurable_pi_apply i))
  have hp (x : Fin j → U) : 0 < m x := Finset.prod_pos fun i _ => (actualAxisRecords true).pos_order (x i)
  have hdvd (x : Fin j → U) (y : Fin s → R) (i : Fin r) :
      (actualAxisRecords (b i)).order (axisProject (b i) (t x y i)) ∣ m x := by
    rw [axisProject_order]
    obtain ⟨v,rfl⟩ := e.surjective i
    rcases v with k | k
    · have h : b (e (Sum.inl k)) = true := decide_eq_true (hL k)
      simp only [h,ite_true,t,e.symm_apply_apply,Sum.elim_inl]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    · have h : b (e (Sum.inr k)) = false := decide_eq_false (hR k)
      simp only [h,Bool.false_eq_true,ite_false,one_dvd]
  have hk (x : Fin j → U) (y : Fin s → R) (i : Fin s)
      (hy : reduce CantorLex (m x) (hp x) (y i) = 0) : C x y = 0 := by
    rw [heval]
    apply hZ _ (m x) (hp x) (hdvd x y) (e (Sum.inr i))
    have h : b (e (Sum.inr i)) = false := decide_eq_false (hR i)
    simp only [t,e.symm_apply_apply,Sum.elim_inr]
    exact axisProject_free_zero_at _ h (0,y i) (m x) (hp x) hy
  have hkill (x : Fin j → U) (y : Fin s → R) : m x • C x y = 0 := by
    rw [heval]
    exact hK _ (m x) (hp x) (hdvd x y)
  have hc : Measurable (fun q : (Fin j → U) × (Fin s → R) => C q.1 q.2) := by
    have h (i : Fin r) : Measurable (fun q : (Fin j→U) × (Fin s→R) => t q.1 q.2 i) := by
      cases h : e.symm i with
      | inl k => exact (by simpa only [t,h,Sum.elim_inl,Function.comp_def] using
          (((measurable_pi_apply k).comp measurable_fst).prodMk
            (measurable_const : Measurable (fun _ : (Fin j→U) × (Fin s→R) => (0:R)))))
      | inr k => exact (by simpa only [t,h,Sum.elim_inr,Function.comp_def] using
          ((measurable_const : Measurable (fun _ : (Fin j→U) × (Fin s→R) => (0:U))).prodMk
            ((measurable_pi_apply k).comp measurable_snd)))
    change Measurable (fun q : (Fin j→U) × (Fin s→R) => C q.1 q.2)
    simp only [heval]
    exact hF.comp (Measurable.of_eval (fun i => (axisProject_measurable (b i)).comp (h i)))
  obtain ⟨Cf,⟨Cr⟩,hCf⟩ := recorded_curry_from_killed_modulus C m hm hp hk hkill hc
  have ht (x : U) : ∃ m : ℕ, 0 < m ∧ m • x = 0 := totalTorsionAnnihilator BOrder x
  obtain ⟨C',⟨Cr'⟩,hr⟩ := (successive_roots U cyclicTorsionHost_add cyclicTorsionHost_neg ht).2.2.2.2.2 j s hJ Cf Cr
  let C₀ : Table (H U) j (CompletionForm CantorLex s) :=
    ((LevelForms CantorLex s).toIntSubmodule.subtype).compMultilinearMap C'
  let fstW (_ : Fin j) := LinearMap.fst ℤ (H U) R
  let sndW (_ : Fin s) := LinearMap.snd ℤ (H U) R
  let V := (MultilinearMap.compLinearMapₗ sndW).compMultilinearMap (C₀.compLinearMap fstW)
  let G : MultilinearMap ℤ (fun _ : Fin r => W) D :=
    (MultilinearMap.curryFinFinset ℤ D W (s:=J) rfl rfl).symm V
  have hGe (z : Fin r → W) :
      G z = (C' (fun k => (z (e (Sum.inl k))).1)).val (fun k => (z (e (Sum.inr k))).2) := rfl
  refine ⟨G,?_,?_⟩
  · have eq : (G : (Fin r → W) → D) = fun z =>
        (C' (fun k => (z (e (Sum.inl k))).1)).val (fun k => (z (e (Sum.inr k))).2) := funext hGe
    rw [eq]
    exact Cr'.eval.comp ((Measurable.of_eval (fun i => (measurable_pi_apply (e (Sum.inl i))).fst)).prodMk
      (Measurable.of_eval (fun i => (measurable_pi_apply (e (Sum.inr i))).snd)))
  · intro x
    rw [hGe]
    simp only [axisLift_first,axisLift_second]
    rw [hr,hCf,heval]
    apply congrArg F
    funext i
    obtain ⟨v,rfl⟩ := e.surjective i
    rcases v with k | k
    · simp only [t,e.symm_apply_apply,Sum.elim_inl]
      exact axisProject_first _ (decide_eq_true (hL k)) _
    · simp only [t,e.symm_apply_apply,Sum.elim_inr]
      exact axisProject_second _ (decide_eq_false (hR k)) _

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.fixed_multi_root_extension
