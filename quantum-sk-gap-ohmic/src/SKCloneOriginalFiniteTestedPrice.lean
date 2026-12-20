module
public import SKClonePhysicalGroupCoreSmoke
public import SKCloneGroupNestedReadSmoke
public import SKCloneOriginalSplitReadCoreSmoke

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n d : ℕ} {I W : Type} [Fintype I] [Fintype W]

/-- The literal original finite constrained pressure in its
two physical pieces: exact zero-test split baseline, and the
actual finite normalized one-site group prediction. This is
the form needed to take the original n-first fiber limit. -/
theorem clone_original_finite_tested_price {Γ β s ε θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hs : 0≤s) (hε : 0≤ε) (hn : 0<n) (k : ℕ) (t : ℕ→ℝ)
    (ht : t 0=0) (hm : Monotone t) (hT : s≤t k) (hL : t (k+1)=t k)
    (u : I→ClockVector) {A : Kern} (hA : positiveClock A) (r : W→Fin d)
    (w : ℕ→ℝ) (hw : ∀ j,w j∈Icc (0:ℝ) 1) (hW : ∀ j,w j≤w (j+1))
    (hE : cloneFreeGroup n (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d (probeMark hβ 0)
        (cloneFiniteTerminalCenter hβ (t k) u A) s) ε)≠0) :
    let ρ := cloneFiniteTerminalCenter hβ (t k) u A
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    let X := (β^2/2) • ρ
    let U := clonePhysicalStaticDriver (cloneOriginalCommonWidth β s t) (cloneOriginalPrivateWidth β s t)
    let R := cloneCompensatorSlope d k β s (probeMark hβ 0) ρ t
    let B := clonePhysicalTerminalMonomial β r
    let F := cloneActualTerminalLog Γ β X (t k) 0 B
    ∀ {C : ℝ} (hF : cloneVecControlled C F),
      let μ := (cloneGroupSpinKernel hΓ hβ X (t k) ∘ₖ
        cloneGroupBiasMarch hF (k+1) U w (fun j=>(hw j).1)) 0
      (n:ℝ)*(∫ g,cloneRestrictedSamplePressure Γ β θ D ε r g ∂disorder n) ≤
        (n:ℝ)*(cloneGroupBackward F (k+1) U w 0-
          (∑ j∈Finset.range (k+1),w j*(R j)^2/2)+
          θ*(∫ p,B p ∂μ)+θ^2/2) +
        Real.sqrt n*(∑ j∈Finset.range (k+1),levelFee (w j) (R j)) +
        (n:ℝ)*β^2*(d:ℝ)^2*ε^2/4 := by
  intro ρ D X U R B F C hF μ
  have hb : Measurable B := Finset.measurable_fun_prod _ fun j _=>
    (mean_tame β (0:Fin 1)).1.comp (measurable_pi_apply (r j))
  have hc (p : Fin d→History 1) : |B p|≤1 := by
    unfold B clonePhysicalTerminalMonomial
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun j _=>mean_abs β (0:Fin 1) (p (r j)))
  let G := cloneActualTerminalLog Γ β X (t k) θ B
  have hfin := clone_finite_physical_group_price (θ:=θ) hΓ hβ hs hε hn k t ht hm hT hL u hA r w
    (fun j=>(hw j).1) (fun j=>(hw j).2) hW hE
  change (n:ℝ)*(∫ g,cloneRestrictedSamplePressure Γ β θ D ε r g ∂disorder n) ≤
    (n:ℝ)*(cloneGroupBackward G (k+1) U w 0-
      (∑ j∈Finset.range (k+1),w j*(R j)^2/2))+
      Real.sqrt n*(∑ j∈Finset.range (k+1),levelFee (w j) (R j))+
      (n:ℝ)*β^2*(d:ℝ)^2*ε^2/4 at hfin
  have hread := (clone_actual_group_read_bound hΓ hβ X (t k) θ hb hc hF (k+1) U w hw 0).2
  change cloneGroupBackward G (k+1) U w 0-cloneGroupBackward F (k+1) U w 0≤
    θ*(∫ p,B p ∂μ)+θ^2/2 at hread
  have hen := mul_le_mul_of_nonneg_left hread (Nat.cast_nonneg n)
  linarith only [hfin,hen]

end SK
end
end
#print axioms SK.clone_original_finite_tested_price
