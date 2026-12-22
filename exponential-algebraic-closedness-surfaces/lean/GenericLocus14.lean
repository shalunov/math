module
public import GenericPartial14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open SurfaceCount SurfaceSigns
variable {I α : Type} {n : ℕ}

theorem interior_family {F : (I → ℝ) → Set (Space n)} (hF : Format true F) :
    Format true (fun x => interior (F x)) := by
  apply format_of
  intro α U x z hx hz
  let P (a : α) r := 0<r ∧ ∀ v : Space n, Local.box v (z a) r → v ∈ F (x a)
  have H : Form true U (fun a => ∃ r, P a r) := by
    apply ex P
    refine (lt (c 0) (fresh true _)).conj ?_
    apply Local.allV
    have hz' : V true (extra (extra U 1) n) (fun a => z a.1.1) := fun i => old (w (hz i)) n
    exact imp (Local.box_form (freshV true _ n) hz' (old (fresh true U) n))
      (evalFormat hF (x := fun a : (α × Point 1) × Point n => x a.1.1) (fun i => old (w (hx i)) n) (freshV true _ n))
  apply H.congr
  intro a
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,fun _ hv => h _ ((Local.box_iff hd).mpr hv)⟩,
    fun ⟨d,hd,h⟩ => ⟨d,hd,fun _ hv => h ((Local.box_iff hd).mp hv)⟩⟩

theorem dense_interior {S : Set (Space n)} (u : Local.Unary) (hS : Local.Def S)
    (hf : interior Sᶜ = ∅) : Dense (interior S) := by
  have h := Local.thin_all u n Sᶜ hS.neg hf
  simpa only [closure_compl,compl_compl] using interior_eq_empty_iff_dense_compl.mp h

def locus {J : Type} (f : J → (I → ℝ) → Space n → ℝ) (x : I → ℝ) :=
  (⋂ j, interior {z | ContinuousAt (f j x) z}) ∩
    (⋂ j, ⋂ i, interior {z | partialGood (f j) i x z})

theorem locus_form {J : Type} [Fintype J] {f : J → (I → ℝ) → Space n → ℝ}
    (hf : ∀ j, SliceGraph true (f j)) : Format true (locus f) := by
  apply format_of
  intro α U x z hx hz
  apply ((Form.all _ (fun j => evalFormat (interior_family (continuous_form (hf j))) hx hz)).conj
    (Form.all _ (fun j => Form.all _ (fun i => evalFormat (interior_family (partial_good_form (hf j) i)) hx hz)))).congr
  intro a;simp [locus]

theorem locus_open {J : Type} [Fintype J] (f : J → (I → ℝ) → Space n → ℝ) (x) :
    IsOpen (locus f x) :=
  (isOpen_iInter_of_finite fun _ => isOpen_interior).inter
    (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_interior)

theorem locus_dense {J : Type} [Fintype J] [Fintype I] (u : Local.Unary)
    {f : J → (I → ℝ) → Space n → ℝ} (hf : ∀ j, SliceGraph true (f j)) (x) :
    Dense (locus f x) := by
  have hi (j : J) : Dense (interior {z | ContinuousAt (f j x) z}) :=
    dense_interior u (fixed_def (continuous_form (hf j)) x) (cont_fail_empty u (hf j) x)
  have hp (j : J) (i : Fin n) : Dense (interior {z | partialGood (f j) i x z}) :=
    dense_interior u (fixed_def (partial_good_form (hf j) i) x)
      (partial_fail_empty (of_unary u) (hf j) i x)
  exact (dense_iInter_of_isOpen (fun _ => isOpen_interior) hi).inter_of_isOpen_right
    (dense_iInter_of_isOpen (fun _ => isOpen_iInter_of_finite fun _ => isOpen_interior)
      (fun j => dense_iInter_of_isOpen (fun _ => isOpen_interior) (hp j)))
    (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_interior)

theorem locus_props {J : Type} {f : J → (I → ℝ) → Space n → ℝ} {x z} (h : z ∈ locus f x) (j : J) :
    ContinuousAt (f j x) z ∧ ∀ i, partialGood (f j) i x z :=
  ⟨interior_subset (mem_iInter.mp h.1 j),fun i => interior_subset (s := {v | partialGood (f j) i x v}) (mem_iInter.mp (mem_iInter.mp h.2 j) i)⟩

end EAC.ResultI.Count.HP.Uniform.Generic14
end
