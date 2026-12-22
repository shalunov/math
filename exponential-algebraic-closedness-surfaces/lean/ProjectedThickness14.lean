module
public import PrincipalPieces14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open Geo SurfaceCount SurfaceSigns
variable {I : Type} {n p m : ℕ} {b : Bool}

def shadow (F : (I → ℝ) → Set (Space n)) (s : Fin m → Fin n) (x : I → ℝ) :=
  (fun v : Space n => v ∘ s) '' F x

theorem shadow_form {F : (I → ℝ) → Set (Space n)} (hf : Format b F) (s : Fin m → Fin n) :
    Format b (shadow F s) := by
  apply format_of
  intro α U x z hx hz
  apply exV (fun a v => v ∈ F (x a) ∧ v ∘ s = z a)
  refine (evalFormat hf (fun i => old (hx i) n) (freshV b U n)).conj ?_
  apply (Form.all _ (fun i => eq (freshV b U n (s i)) (old (hz i) n))).congr
  exact fun _ => ⟨fun h => funext h,fun e i => congrFun e i⟩

theorem shadow_dim {S : Set (Space n)} (hd : DimLE p S) (s : Fin m ↪ Fin n) :
    DimLE p ((fun v : Space n => v ∘ s) '' S) := by
  intro a
  rw [image_image]
  exact hd (a.trans s)

def lift (s : Fin p ↪ Fin n) : Fin (p+1) ↪ Fin (n+1) :=
  ⟨Fin.cons 0 (fun i => (s i).succ),Fin.cons_injective_iff.mpr
    ⟨by rintro ⟨i,hi⟩;exact Fin.succ_ne_zero _ hi,fun _ _ h => s.injective (Fin.succ_injective _ h)⟩⟩

theorem project_put (s : Fin p ↪ Fin n) (v : Space n) (y : ℝ) :
    Local.put y v ∘ lift s = Local.put y (v ∘ s) := by
  funext j
  cases j using Fin.cases <;> rfl

/-- Thick one-dimensional fibres cost one full intrinsic dimension in every
ambient dimension, including non-coordinate-flat singular and exceptional loci. -/
theorem thick_drop (un : b = true → Local.Unary) {F : (I → ℝ) → Set (Space (n+1))} (hf : Format b F)
    (x : I → ℝ) (hd : DimLE (p+1) (F x)) : DimLE p (bad F x) := by
  intro s
  let G := shadow F (lift s)
  have hG : Format b G := shadow_form hf _
  have hdim : DimLE (p+1) (G x) := shadow_dim hd (lift s)
  have empty : interior (bad G x) = ∅ := by
    cases b
    · exact semi_bad_interior hG x hdim
    exact bad_interior (un rfl) hG x hdim
  apply subset_empty_iff.mp
  apply (interior_mono _).trans empty.le
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨t,ht⟩ := hv
  refine ⟨t,interior_mono ?_ ht⟩
  exact fun y hy => ⟨Local.put y v,hy,project_put s v y⟩

theorem plugMap {α : Type} {U : Set (α → ℂ)} {f : (I → ℝ) → Space p → Space n}
    (hf : ∀ j, SliceGraph b (fun x v => f x v j))
    {x : α → I → ℝ} {v : α → Space p} (hx : V b U x) (hv : V b U v)
    (P : α → Space n → Prop) (hh : Form b (extra U n) (fun a => P a.1 (Local.readV a.2))) :
    Form b U (fun a => P a (f (x a) (v a))) := by
  apply (exV (fun a w => f (x a) (v a) = w ∧ P a w) (Form.conj _ hh)).congr
  · exact fun a => by simp
  apply (Form.all _ (fun i => hf i (fun j => old (hx j) n) (fun j => old (hv j) n) (freshV b U n i))).congr
  exact fun _ => ⟨fun h => funext h,fun e i => congrFun e i⟩

end EAC.ResultI.Count.HP.Uniform.Generic14
end
