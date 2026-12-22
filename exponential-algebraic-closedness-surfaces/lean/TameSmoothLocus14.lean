module
public import ContinuousPartial14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open SurfaceCount SurfaceSigns
variable {I : Type}

/-- An explicit finite-order formula for a dense open smooth locus. No domain
closure is substituted for the graph, and family parameters are never perturbed. -/
def smoothLocus (r : ℕ) (f : (I → ℝ) → Space 2 → ℝ) (x : I → ℝ) : Set (Space 2) :=
  match r with
  | 0 => interior {z | ContinuousAt (f x) z}
  | k+1 => locus (fun _ : Unit => f) x ∩
    ⋂ i : Fin 2, smoothLocus k (fun x => delta i (f x)) x

theorem smooth_format (r : ℕ) {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) :
    Format true (smoothLocus r f) := by
  induction r generalizing f with
  | zero => exact interior_family (continuous_form hf)
  | succ k ih =>
    apply format_of
    intro α U x z hx hz
    apply ((evalFormat (locus_form (f := fun _ : Unit => f) (fun _ => hf)) hx hz).conj
      (Form.all _ (fun i : Fin 2 => evalFormat (ih (f := fun x => delta i (f x)) (deltaForm (f := f) hf i)) hx hz))).congr
    intro a;simp [smoothLocus]

theorem smooth_open (r : ℕ) (f : (I → ℝ) → Space 2 → ℝ) (x) : IsOpen (smoothLocus r f x) := by
  induction r generalizing f with
  | zero => exact isOpen_interior
  | succ k ih => exact (locus_open _ _).inter (isOpen_iInter_of_finite (fun i => ih _))

theorem smooth_dense [Fintype I] (u : Local.Unary) (r : ℕ)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph true f) (x) : Dense (smoothLocus r f x) := by
  induction r generalizing f with
  | zero => exact dense_interior u (fixed_def (continuous_form hf) x) (cont_fail_empty u hf x)
  | succ k ih =>
    exact (locus_dense u (f := fun _ : Unit => f) (fun _ => hf) x).inter_of_isOpen_right
      (dense_iInter_of_isOpen (fun i : Fin 2 => smooth_open k (fun x => delta i (f x)) x)
        (fun i => ih (deltaForm hf i)))
      (isOpen_iInter_of_finite (fun i : Fin 2 => smooth_open k (fun x => delta i (f x)) x))

theorem smooth_correct (r : ℕ) (f : (I → ℝ) → Space 2 → ℝ) (x) :
    ContDiffOn ℝ r (f x) (smoothLocus r f x) := by
  induction r generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun z hz => (interior_subset (s := {v | ContinuousAt (f x) v}) hz : ContinuousAt (f x) z).continuousWithinAt
  | succ k ih =>
    let S := smoothLocus (k+1) f x
    have ho : IsOpen S := smooth_open _ _ _
    have sub (i : Fin 2) : S ⊆ smoothLocus k (fun x => delta i (f x)) x := fun _ h => mem_iInter.mp h.2 i
    have next (i : Fin 2) : ContDiffOn ℝ k (delta i (f x)) S := (ih _).mono (sub i)
    have diff (z) (hz : z ∈ S) : HasFDerivAt (f x) (grad (f x) z) z :=
      coordinate_chain ho hz (fun w hw i => (locus_props (f := fun _ : Unit => f) hw.1 ()).2 i)
        (fun i => (next i).continuousOn.continuousAt (ho.mem_nhds hz))
    change ContDiffOn ℝ ((k:WithTop ℕ∞)+1) (f x) S
    rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun z hz => (diff z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply ContDiffOn.congr (f := grad (f x)) _ (fun z hz => (diff z hz).fderiv)
    exact ContDiffOn.sum (fun i _ => (next i).smul_const _)

/-- Joint C^r regularity of arbitrary definable bivariate functions on an
explicit, uniform, open dense stratum, with the remainder of dimension ≤1. -/
theorem generic_smooth [Fintype I] (u : Local.Unary) (r : ℕ) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph true f) : ∃ U : (I → ℝ) → Set (Space 2),
      Format true U ∧ ∀ x, IsOpen (U x) ∧ Dense (U x) ∧ DimLE 1 (U x)ᶜ ∧
        ∀ z ∈ U x, ContDiffAt ℝ r (f x) z := by
  refine ⟨smoothLocus r f,smooth_format r hf,fun x => ?_⟩
  have ho := smooth_open r f x
  have hd := smooth_dense u r hf x
  exact ⟨ho,hd,lower_of_empty (interior_eq_empty_iff_dense_compl.mpr (by simpa using hd)),
    fun z hz => (smooth_correct r f x).contDiffAt (ho.mem_nhds hz)⟩
end EAC.ResultI.Count.HP.Uniform.Generic14
end
