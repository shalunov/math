module
public import SKClonePhysicalBridgeGridMass

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β s q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

def clonePhysicalCutLoopRead (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (α : Measure ↥Band) (s q : ℝ) (B : History 1→ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  let a := clockIndex k s
  let b := clockIndex k q
  let r := width β k
  let w := fun j=>slabMass α k (a+j)
  pull r w (b-a) (printedScalarTerminal Γ β X (level k b))
    (cloneOriginalSingleSpinRead hΓ hβ X (level k b) B) u

/-- At the original physical top q, the same held-u continuation
kernel L is uniformly the literal clipped heat kernel, in every
bounded measurable one-loop test. No averaging over u or alternate
forward law is introduced before taking this limit. -/
theorem clone_original_bridge_cut_read_all_tests (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (hs : s∈Icc (0:ℝ) 1) (hq : q∈Icc (0:ℝ) 1) (hsq : s≤q)
    (hα : ∀ᵐ z ∂α,z.val≤q) {L : Kernel ℝ (History 1)}
    (hL : cloneOriginalContinuationCertificate hΓ hβ X α s L) :
    ∀ ε>0,∀ᶠ k in atTop,∀ u (B : History 1→ℝ),Measurable B→(∀ p,|B p|≤1)→
      |clonePhysicalCutLoopRead hΓ hβ X α s q B k u-(∫ p,B p ∂L u)|<ε := by
  intro ε he
  let θ := ε/4
  let τ := ε*θ/32
  have hθ : 0<θ := by positivity
  have hτ : 0<τ := by positivity
  filter_upwards [hL (ε/2) (half_pos he),(modulus_vanish β).eventually (gt_mem_nhds hτ)]
    with k hk hw u B hB hc
  let a := clockIndex k s
  let r := width β k
  let w := fun j=>slabMass α k (a+j)
  let M := pull r w (k+1-a) (printedScalarTerminal Γ β X 1)
        (cloneOriginalSingleSpinRead hΓ hβ X 1 B) u
  let C := clonePhysicalCutLoopRead hΓ hβ X α s q B k u
  let E := ∫ p,B p ∂L u
  have h₁ : |M-E|<ε/2 := hk u B hB hc
  have h₂ : |M-C|≤(4*heatModulus r+θ^2/2)/θ :=
    (clone_original_scalar_cut_closed_concrete hΓ hβ hs hq hsq le_rfl hα X B hB hc k hθ u).2
  have h₃ : |C-M|<ε/2 := by
    rw [abs_sub_comm C M]
    refine h₂.trans_lt ((div_lt_iff₀ hθ).mpr ?_)
    dsimp only [τ,θ] at hw ⊢
    change 2*heatModulus (width β k)<ε*(ε/4)/32 at hw
    dsimp only [r]
    nlinarith only [hw,sq_pos_of_pos he]
  exact (abs_sub_le C M E).trans_lt ((add_lt_add h₃ h₁).trans_eq (add_halves ε))

end SK
end
end
#print axioms SK.clone_original_bridge_cut_read_all_tests
