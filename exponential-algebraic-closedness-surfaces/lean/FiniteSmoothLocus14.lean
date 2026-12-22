module
public import FiniteGradient14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Generic14 SurfaceCount SurfaceSigns
variable {I : Type} {b : Bool} {n : ℕ}

/-- An explicit finite-order formula for a dense open smooth locus. No domain
closure is substituted for the graph, and family parameters are never perturbed. -/
def smoothRegion (r : ℕ) (f : (I → ℝ) → Space n → ℝ) (x : I → ℝ) : Set (Space n) :=
  match r with
  | 0 => interior {z | ContinuousAt (f x) z}
  | k+1 => Generic14.locus (fun _ : Unit => f) x ∩
    ⋂ i : Fin n, smoothRegion k (fun x => delta i (f x)) x

theorem region_format (r : ℕ) {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) :
    Format b (smoothRegion r f) := by
  induction r generalizing f with
  | zero => exact interior_format (cont_format hf)
  | succ k ih =>
    apply format_of
    intro α U x z hx hz
    apply ((evalFormat (locus_format (f := fun _ : Unit => f) (fun _ => hf)) hx hz).conj
      (Form.all _ (fun i : Fin n => evalFormat (ih (f := fun x => delta i (f x)) (deltaForm (f := f) hf i)) hx hz))).congr
    intro a;simp [smoothRegion]

theorem region_open (r : ℕ) (f : (I → ℝ) → Space n → ℝ) (x) : IsOpen (smoothRegion r f x) := by
  induction r generalizing f with
  | zero => exact isOpen_interior
  | succ k ih => exact (locus_open _ _).inter (isOpen_iInter_of_finite (fun i => ih _))

theorem region_dense [Fintype I] (u : Tameness b) (r : ℕ)
    {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) (x) : Dense (smoothRegion r f x) := by
  induction r generalizing f with
  | zero => exact dense_good u (cont_format hf) x (fail_empty u hf x)
  | succ k ih =>
    exact (locusDense u (f := fun _ : Unit => f) (fun _ => hf) x).inter_of_isOpen_right
      (dense_iInter_of_isOpen (fun i : Fin n => region_open k (fun x => delta i (f x)) x)
        (fun i => ih (deltaForm hf i)))
      (isOpen_iInter_of_finite (fun i : Fin n => region_open k (fun x => delta i (f x)) x))

theorem region_correct (r : ℕ) (f : (I → ℝ) → Space n → ℝ) (x) :
    ContDiffOn ℝ r (f x) (smoothRegion r f x) := by
  induction r generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun z hz => (interior_subset (s := {v | ContinuousAt (f x) v}) hz : ContinuousAt (f x) z).continuousWithinAt
  | succ k ih =>
    let S := smoothRegion (k+1) f x
    have ho : IsOpen S := region_open _ _ _
    have sub (i : Fin n) : S ⊆ smoothRegion k (fun x => delta i (f x)) x := fun _ h => mem_iInter.mp h.2 i
    have next (i : Fin n) : ContDiffOn ℝ k (delta i (f x)) S := (ih _).mono (sub i)
    have diff (z) (hz : z ∈ S) : HasFDerivAt (f x) (grad (f x) z) z :=
      full_gradient ho hz (fun w hw i => (locus_props (f := fun _ : Unit => f) hw.1 ()).2 i)
        (fun i => (next i).continuousOn.continuousAt (ho.mem_nhds hz))
    change ContDiffOn ℝ ((k:WithTop ℕ∞)+1) (f x) S
    rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun z hz => (diff z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply ContDiffOn.congr (f := grad (f x)) _ (fun z hz => (diff z hz).fderiv)
    exact ContDiffOn.sum (fun i _ => (next i).smul_const _)


/-- Uniform, definable, dense-open genuine C^r stratum of arbitrary scalar or
finite-vector maps, in any positive source dimension and either language. -/
theorem generic_smooth_maps {m : ℕ} [Fintype I] (un : Tameness b) (r : ℕ)
    {f : (I → ℝ) → Space (n+1) → Space m}
    (hf : ∀ i, SliceGraph b (fun x v => f x v i)) :
    ∃ U : (I → ℝ) → Set (Space (n+1)), Format b U ∧ ∀ x,
      IsOpen (U x) ∧ Dense (U x) ∧ DimLE n (U x)ᶜ ∧
      ∀ z∈U x, ContDiffAt ℝ r (f x) z := by
  let U (x : I → ℝ) := ⋂ i : Fin m, smoothRegion r (fun x v => f x v i) x
  have code : Format b U := by
    apply format_of
    intro α W x v hx hv
    exact (Form.all _ fun j => evalFormat (region_format r (f := fun x v => f x v j) (hf j)) hx hv).congr fun a => by simp [U]
  refine ⟨U,code,?_⟩
  intro x
  have O (i : Fin m) := region_open r (fun x v => f x v i) x
  have dense : Dense (U x) := dense_iInter_of_isOpen O (fun i => region_dense un r (hf i) x)
  refine ⟨isOpen_iInter_of_finite O,dense,lower_of_empty (interior_eq_empty_iff_dense_compl.mpr (by simpa using dense)),?_⟩
  intro z hz
  apply contDiffAt_pi.mpr
  exact fun i => (region_correct r _ x).contDiffAt ((O i).mem_nhds (mem_iInter.mp hz i))
end EAC.ResultI.Count.HP.Uniform.Tame14
end
