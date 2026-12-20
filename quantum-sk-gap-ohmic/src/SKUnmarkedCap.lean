module
public import SKProbeRemoval

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β ε : ℝ} {F : Kern → ℝ} {K D : Kern}

theorem unmarked_tilt (hg : 0 ≤ Γ) (hb : 0 < β) {n : ℕ} (g : Sample n) :
    tiltedPathLaw Γ β 0 g = gibbsLoops (potential (fun i => coupling i g)) Γ β := by
  have e : (fun p => ENNReal.ofReal (pathWeight β 1 0 0 g p)) = expG β g := by
    ext p; simp [pathWeight,markTerm,expG]
  have a := div_pos (partition_pos (basis (energy g) Γ) β)
    (partition_pos (basis (0 : Cube n → ℝ) Γ) β)
  have b := marked_zero hg hb g
  rw [markedZ,← free_partition] at b
  rw [tiltedPathLaw,e,physical_tilt hg hb,b,smul_smul,← ENNReal.ofReal_mul (inv_pos.mpr a).le,
    inv_mul_cancel₀ a.ne',ENNReal.ofReal_one,one_smul,original_path_law g hg hb.le]
  rfl

def PhysicalCap (Γ : ℝ) (hb : 0 < β) (F : Kern → ℝ) (w : ℝ) (D : Kern) :=
  D ∈ optimizerSet β F 0 ∧
  (∀ Y ∈ optimizerSet β F 0, oscProbe β Y w ≤ oscProbe β D w) ∧
  HasDerivWithinAt (fun t : ℝ => envelope β F (t • probeMark hb w)) (oscProbe β D w) (Ioi 0) 0 ∧
  ∃ (u : ℕ → ℝ) (Y : ℕ → Kern), Tendsto u atTop (𝓝 0) ∧ Tendsto Y atTop (𝓝 D) ∧
    ∀ j, 0 < u j ∧ Y j ∈ optimizerSet β F (u j • probeMark hb w) ∧
      HarmonicLimit Γ hb F (u j • probeMark hb w) (Y j)

theorem probe_cap_exists (hg : 0 ≤ Γ) (hb : 0 < β) (h : CorrectedLimit Γ β F) (w : ℝ) :
    ∃ D, PhysicalCap Γ hb F w D := by
  let J := probeMark hb w
  let t := fun k : ℕ => 1/((k:ℝ)+1)
  have l : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have s : Tendsto (fun k => t k • J) atTop (𝓝 0) := by simpa using l.smul_const J
  choose Y d a using fun k => harmonic_lift hg hb h (t k • J)
  obtain ⟨A,φ,m,p,y⟩ := perturbed_subseq hg hb h (v:=Y) s d
  have u (j) : 0 < t (φ j) := by unfold t;positivity
  have v : FromRight β F J A := ⟨t ∘ φ,Y ∘ φ,l.comp m.tendsto_atTop,p,fun j => ⟨u j,d _⟩⟩
  obtain ⟨B,b,k,r⟩ := right_slope hg hb h 0 J
  have f := le_antisymm (right_maximizes hg hb h v (Y:=B) b) (k A y)
  have q : inner ℝ B J = oscProbe β A w := f.trans (probe_pair hb A w)
  refine ⟨A,y,fun T z => ?_,by simpa only [zero_add,q] using r,
    t ∘ φ,Y ∘ φ,l.comp m.tendsto_atTop,p,fun j => ⟨u j,d _,a _⟩⟩
  rw [← probe_pair hb,← probe_pair hb]
  exact right_maximizes hg hb h v z

theorem unmarked_physical_caps (hg : 0 ≤ Γ) (hb : 0 < β) :
    let F := physicalF Γ β
    ∃ (W : ℝ → Kern) (D : Kern), (∀ w, PhysicalCap Γ hb F w (W w)) ∧
      D ∈ optimizerSet β F 0 ∧ (∀ Y ∈ optimizerSet β F 0, ‖D‖^2 ≤ ‖Y‖^2) ∧ MomentFloor Γ β D ∧
      ∀ ε : ℝ, 0 < ε → ∃ (δ C : ℝ) (B : ∀ n, Set (Sample n)),
        0 < δ ∧ 0 < C ∧ SmallEvent disorder B ∧ ∀ᶠ n in atTop, ∀ g ∉ B n,
        (gibbsLoops (potential (fun i => coupling i g)) Γ β).real
          {p | ∃ w : ℝ, oscProbe β (W w) w + ε ≤ oscProbe β (crossQ β p p) w} ≤
            C * Real.exp (-(n*δ)) := by
  have h := physicalF_exact hg hb
  choose W z using probe_cap_exists hg hb h
  obtain ⟨D,d,r,v⟩ := least_contact_floor hg hb h
  refine ⟨W,D,z,d,fun _ b => r _ b,v,fun ε he => ?_⟩
  obtain ⟨δ,C,B,a,b,c,q⟩ := marked_tube hg hb h 0 ε he
  refine ⟨δ,C,B,a,b,c,?_⟩
  filter_upwards [q] with n hn g j
  rw [← unmarked_tilt hg hb g]
  have := tilted_prob hg hb 0 g
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hn g j)
  rintro p ⟨w,t⟩ A u
  have e : oscProbe β (crossQ β p p) w = oscProbe β (Qblock β p) w := by
    rw [← finite_probe hb,← probe_pair hb,real_inner_comm]
  rw [e] at t
  exact le_trans (by linarith [(z w).2.1 A u])
    ((le_abs_self _).trans (probe_change hb (Qblock β p) A w))

-- REPORTS
end SK
end
end
#check SK.unmarked_tilt
#print axioms SK.unmarked_tilt
#check SK.probe_cap_exists
#print axioms SK.probe_cap_exists
#check SK.unmarked_physical_caps
#print axioms SK.unmarked_physical_caps
