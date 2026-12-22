module
public import ManyCapture14
public import CaptureSelector14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo SurfaceCount Capture14

/-- A parametrized definable subset of a transverse fibre of arbitrary
dimension, with a single horizontal index t. -/
def VectorRel (flag : Bool) (R : (I → ℝ) → ℝ → Space p → Prop) :=
  ∀ {α : Type} {U : Set (α → ℂ)} {x : α → I → ℝ} {t : α → ℝ} {v : α → Space p},
    V flag U x → T flag U t → V flag U v → Form flag U (fun a => R (x a) (t a) (v a))

theorem put_tail (v : Space (p+1)) : Local.put (v 0) (Fin.tail v) = v := by
  funext j;cases j using Fin.cases <;> rfl

/-- Definable simultaneous selection on nonempty bounded vector fibres.
The selected curve is one fixed formula family before the parameters, with
no compactness, closedness, interiority or attainment assumptions. -/
theorem sample_vector [Fintype I] (un : Scalar flag) (p : ℕ)
    {R : (I → ℝ) → ℝ → Space p → Prop} (hR : VectorRel flag R) :
    ∃ g : (I → ℝ) → ℝ → Space p, Curve flag g ∧
      ∀ x t, (∃ v, inBox v ∧ R x t v) → inBox (g x t) ∧ R x t (g x t) := by
  induction p with
  | zero =>
    refine ⟨fun _ _ => 0,fun i => Fin.elim0 i,?_⟩
    rintro x t ⟨v,hv,hr⟩
    simpa [show v=0 by funext i;exact Fin.elim0 i] using And.intro hv hr
  | succ p ih =>
    let Q := fun x t (a : ℝ) => ∃ v : Space p, inBox (Local.put a v) ∧ R x t (Local.put a v)
    have hQ : Rel flag Q := by
      intro α U x t a hx ht ha
      apply exV (fun z v => inBox (Local.put (a z) v) ∧ R (x z) (t z) (Local.put (a z) v))
      have hv := putTerms (old ha p) (freshV flag U p)
      exact (box_form hv).conj (hR (fun i => old (hx i) p) (old ht p) hv)
    obtain ⟨g,hg,gs⟩ := sample un hQ
    let S := fun x t (v : Space p) => inBox (Local.put (g x t) v) ∧ R x t (Local.put (g x t) v)
    have hS : VectorRel flag S := by
      intro α U x t v hx ht hv
      apply plug hg hx ht (fun z a => inBox (Local.put a (v z)) ∧ R (x z) (t z) (Local.put a (v z)))
      have ha := putTerms (fresh flag U) (wv hv)
      exact (box_form ha).conj (hR (wv hx) (w ht) ha)
    obtain ⟨f,hf,fs⟩ := ih hS
    refine ⟨fun x t => Local.put (g x t) (f x t),?_,?_⟩
    · intro j; cases j using Fin.cases with
      | zero => exact hg
      | succ j => exact hf j
    rintro x t ⟨v,hv,hr⟩
    obtain ⟨w,hw,hh⟩ := gs x t ⟨v 0,abs_le.mp (hv 0),Fin.tail v,by simpa only [put_tail] using hv,by simpa only [put_tail] using hr⟩
    exact (fs x t ⟨w,fun i => hw i.succ,hw,hh⟩).2

end EAC.ResultI.Count.HP.Uniform.ManyCapture14
