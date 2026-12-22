module
public import VectorSample14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo SurfaceCount Capture14

def quotientSlots (z : Space (p+p)) : Space p := fun j => z (j.castAdd p)/z (j.natAdd p)
def packSlots (v : Space p) : Space (p+p) :=
  Fin.append (fun i => v i/(1+|v i|)) (fun i => 1/(1+|v i|))

theorem pack_box (v : Space p) : inBox (packSlots v) := by
  intro i;cases i using Fin.addCases with
  | left j =>
    have hp : 0 < 1+|v j| := by positivity
    simp only [packSlots,Fin.append_left,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    linarith
  | right j =>
    have hp : 0 < 1+|v j| := by positivity
    simp only [packSlots,Fin.append_right,abs_div,abs_one,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    linarith [abs_nonneg (v j)]

theorem quotient_pack (v : Space p) : quotientSlots (packSlots v) = v := by
  funext j
  simp only [quotientSlots,packSlots,Fin.append_left,Fin.append_right]
  have h : 1+|v j|≠0 := by positivity
  field_simp

theorem quotient_terms {v : α → Space (p+p)} (hv : V flag U v) :
    V flag U (fun a => quotientSlots (v a)) := by
  intro j
  simpa only [quotientSlots,T,Complex.ofReal_div] using (hv (j.castAdd p)).div (hv (j.natAdd p))

theorem sample_unbounded [Fintype I] (un : Scalar flag)
    {R : (I → ℝ) → ℝ → Space p → Prop} (hR : VectorRel flag R) :
    ∃ g : (I → ℝ) → ℝ → Space p, Curve flag g ∧
      ∀x t,(∃v,R x t v) → R x t (g x t) := by
  let S := fun x t (v : Space (p+p)) => R x t (quotientSlots v)
  have hS : VectorRel flag S := by
    intro α U x t v hx ht hv
    exact hR hx ht (quotient_terms hv)
  obtain ⟨f,hf,h⟩ := sample_vector un _ hS
  refine ⟨fun x t => quotientSlots (f x t),?_,?_⟩
  · intro j α U x t y hx ht hy
    apply Ruled.plug_curve hf hx ht (fun a v => quotientSlots v j = y a)
    exact eq (quotient_terms (freshV flag U _) j) (old hy _)
  rintro x t ⟨v,hv⟩
  exact (h x t ⟨packSlots v,pack_box v,by simpa only [S,quotient_pack] using hv⟩).2

def SlotRel (flag : Bool) (R : (I→ℝ) → ℝ → (S→ℝ) → Prop) :=
  ∀ {α : Type} {U : Set (α→ℂ)} {x : α→I→ℝ} {t : α→ℝ} {v : α→S→ℝ},
      V flag U x → T flag U t → V flag U v → Form flag U (fun a => R (x a) (t a) (v a))

/-- Simultaneous definable choice of arbitrarily large real-valued recipe
slots, not just bounded coordinates. The slots may bundle a whole finite
atlas with different coefficient types; their uniform formula is fixed. -/
theorem choose_slots [Fintype I] [Fintype S] (un : Scalar flag) {R : (I→ℝ) → ℝ → (S→ℝ) → Prop}
    (hR : SlotRel flag R) : ∃ f : (I→ℝ) → ℝ → S→ℝ, (∀ j, MapR flag (fun x t => f x t j)) ∧
      ∀ x t,(∃ v,R x t v) → R x t (f x t) := by
  classical
  let e := Fintype.equivFin S
  let T := fun x t (v : Space (Fintype.card S)) => R x t (v ∘ e)
  have hT : VectorRel flag T := by
    intro α U x t v hx ht hv;exact hR hx ht (fun j => hv (e j))
  obtain ⟨g,hg,hs⟩ := sample_unbounded un hT
  refine ⟨fun x t => g x t ∘ e,fun j => hg (e j),?_⟩
  rintro x t ⟨v,hv⟩
  have eV : (v ∘ e.symm) ∘ e = v := by funext j;simp
  exact hs x t ⟨v ∘ e.symm,by simpa only [T,eV] using hv⟩

end EAC.ResultI.Count.HP.Uniform.ManyCapture14
