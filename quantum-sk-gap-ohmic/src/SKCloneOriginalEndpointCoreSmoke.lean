module
public import SKCloneOriginalTrueFiberPressureSmoke
public import SKCloneOriginalAllArityFiberNativeSmoke

/- BEGIN EXACT SOURCE SKCloneOriginalEndpointClocks.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β s T q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

theorem clone_original_clockIndex_top (k : ℕ) : clockIndex k 1=k+1 := by
  have h : (k:ℝ)+1=((k+1:ℕ):ℝ) := (Nat.cast_succ k).symm
  rw [clockIndex,one_mul,h,Nat.floor_natCast]

theorem clone_original_floor_mesh_closed (_hs : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1)
    (hST : s≤T) (k : ℕ) :
    clockIndex k s≤clockIndex k T ∧ level k (clockIndex k T)≤T := by
  refine ⟨?_,(left_index k hT).2.1⟩
  unfold clockIndex
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right hST (by positivity))

/-- At the true cap T=1 there is simply no virtual last cell to
eliminate. The same cutoff bound holds with the endpoint included. -/
theorem clone_original_scalar_cut_closed_concrete (hΓ : 0≤Γ) (hβ : 0<β)
    (hS : s∈Icc (0:ℝ) 1) (hT : T∈Icc (0:ℝ) 1) (hST : s≤T)
    (hQT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (X : Kern)
    (B : History 1→ℝ) (hB : Measurable B) (hcap : ∀ p,|B p|≤1)
    (k : ℕ) {θ : ℝ} (hθ : 0<θ) (x : ℝ) :
    let a := clockIndex k s
    let b := clockIndex k T
    let w := fun j=>slabMass α k (a+j)
    let r := width β k
    let F := printedScalarTerminal Γ β X
    let G := fun T=>cloneOriginalSingleSpinRead hΓ hβ X T B
    |heatTower w (fun _=>r) (k+1-a) (F 1) x -
      heatTower w (fun _=>r) (b-a) (F (level k b)) x|≤2*heatModulus r ∧
    |pull r w (k+1-a) (F 1) (G 1) x - pull r w (b-a) (F (level k b)) (G (level k b)) x|≤
      (4*heatModulus r+θ^2/2)/θ := by
  rcases hT.2.eq_or_lt with ht|ht
  · subst T
    have hR := modulus_positive (width β k)
    simp only [clone_original_clockIndex_top,level_top,sub_self,abs_zero]
    exact ⟨mul_nonneg (by norm_num) hR,div_nonneg (by positivity) hθ.le⟩
  · exact clone_original_scalar_cut_concrete hΓ hβ hS ⟨hT.1,ht⟩ hST hQT hα X B hB hcap k hθ x

/-- The full continuation at s=1 is the literal physical
terminal law, since no relative scalar clock remains. -/
theorem clone_original_actual_continuation_grid_closed (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (hs : s∈Icc (0:ℝ) 1) :
    let F := printedScalarTerminal Γ β X 1
    let G := fun B=>cloneOriginalSingleSpinRead hΓ hβ X 1 B
    let a := fun k=>clockIndex k s
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      ∀ ε>0,∀ᶠ k in atTop,∀ y (B : History 1→ℝ),Measurable B→(∀ p,|B p|≤1)→
        |pull (width β k) (fun j=>slabMass α k (a k+j)) (k+1-a k) F (G B) y-
          (∫ p,B p ∂L y)|<ε := by
  rcases hs.2.eq_or_lt with he|he
  · subst s
    refine ⟨cloneOriginalTerminalKernel hΓ hβ X 1,inferInstance,fun ε hε=>?_⟩
    refine Eventually.of_forall (fun k y B _ _=>?_ )
    simp only [clone_original_clockIndex_top,Nat.sub_self]
    change |(∫ p,B p ∂cloneOriginalTerminalKernel hΓ hβ X 1 y)-
      (∫ p,B p ∂cloneOriginalTerminalKernel hΓ hβ X 1 y)|<ε
    rw [sub_self,abs_zero]
    exact hε
  · exact clone_original_actual_continuation_grid hΓ hβ X ⟨hs.1,he⟩

end SK
end
end
#print axioms SK.clone_original_scalar_cut_closed_concrete
#print axioms SK.clone_original_actual_continuation_grid_closed

/- END EXACT SOURCE SKCloneOriginalEndpointClocks.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalEndpointContinuation.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- At the fully saturated common split the true finite group
contains no private cells: its mixed test is an integral of the
actual terminal product against the genuine top bias. -/
theorem clone_original_grouped_at_full_endpoint {I : Type} [Fintype I]
    (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (B : I→History 1→ℝ) (hB : ∀ i,Measurable (B i)) (hc : ∀ i p,|B i p|≤1)
    {η : ℝ→ProbabilityMeasure ℝ} (hη : actualForward hΓ hβ X α η) :
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ X α 1 L ∧
      Tendsto (fun k=>
        let a := clockIndex k 1
        let w := slabMass α k
        let w' := fun j=>w (a+j)
        let r := width β k
        let F := printedScalarTerminal Γ β X (level k a)
        pull r w a (heatTower w' (fun _=>r) (a-a) F)
          (fun y=>∏ i,pull r w' (a-a) F (cloneOriginalSingleSpinRead hΓ hβ X (level k a) (B i)) y) 0)
        atTop (𝓝 (∫ y,∏ i,(∫ p,B i p ∂L y) ∂(η 1).toMeasure)) := by
  let L := cloneOriginalTerminalKernel hΓ hβ X 1
  refine ⟨L,inferInstance,?_,?_⟩
  · intro ε hε
    exact Eventually.of_forall (fun k y G _ _=>by
      rw [clone_original_clockIndex_top,Nat.sub_self]
      change |(∫ p,G p ∂L y)-(∫ p,G p ∂L y)|<ε
      rw [sub_self,abs_zero]
      exact hε)
  · let G := fun y=>∏ i,(∫ p,B i p ∂L y)
    let panel := fun p : I→History 1=>∏ i,B i (p i)
    have hPanel : Measurable panel := Finset.measurable_fun_prod _ (fun i _=>(hB i).comp (measurable_pi_apply i))
    have hPc (p : I→History 1) : |panel p|≤1 := by
      unfold panel
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hc i _)
    have hTrack : tracks (fun k=>clockIndex k 1) 1 :=
      tracks_floor (r:=fun _=>(1:ℝ)) (fun _=>by simp) tendsto_const_nhds
    have e := clone_pass12_after_top_terminal_predictor hΓ hβ X hη (by simp : (1:ℝ)∈Icc 0 1)
      hTrack hPanel hPc
    have eq (y : ℝ) : cloneTerminalPanelRead hΓ hβ X 1 panel y=G y := by
      unfold cloneTerminalPanelRead panel G L
      have (i : I) : IsProbabilityMeasure (cloneOriginalTerminalKernel hΓ hβ X 1 y) := inferInstance
      exact integral_fintype_prod_eq_prod B
    simp_rw [eq] at e
    have hTame : Tame G := by
      have hT (i : I) := clone_original_single_spin_read_tame hΓ hβ X 1 (hB i) (hc i)
      refine ⟨Finset.measurable_fun_prod _ (fun i _=>(hT i).1.1),1,fun y=>?_⟩
      unfold G
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>(hT i).2 y)
    refine e.congr' (Eventually.of_forall fun k=>?_ )
    have hb := clone_original_full_prefix_bias (α:=α) hΓ hβ X k (k+1) hTame
    have hF : trailing Γ β X α k (k+1)=printedScalarTerminal Γ β X 1 := by
      simp [trailing,suffix,printed_terminal_eq,heatTower]
    rw [hF] at hb
    simp only [clone_original_clockIndex_top,level_top,Nat.sub_self,heatTower,pull]
    exact hb.symm

end SK
end
end
#print axioms SK.clone_original_grouped_at_full_endpoint

/- END EXACT SOURCE SKCloneOriginalEndpointContinuation.lean -/
