module
public import UniformRanks14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Geo SurfaceCount Generic14 SurfaceSigns Product14 Trace14 Capture14 VectorPivot14
variable {I α : Type} {N n r : ℕ} {b : Bool} {U : Set (α → ℂ)}
abbrev Encoded (b : Bool) (f : VectorPivot14.Map I n) := ∀ j, SliceGraph b (VectorPivot14.coord f j)
theorem regular_form {f : VectorPivot14.Map I n} (hf : Encoded b f) (N : ℕ) : Format b (VectorPivot14.regular f N) := by
  apply format_of;intro α U x v hx hv
  exact (Form.all _ (fun j => evalFormat (smoothFormat N (hf j)) hx hv)).congr fun a => by simp [VectorPivot14.regular]
theorem regular_dense [Fintype I] {f : VectorPivot14.Map I n} (un : Tameness b) (hf : Encoded b f) (N : ℕ) (x) :
    Dense (VectorPivot14.regular f N x) := dense_iInter_of_isOpen (fun j => smooth_open N (VectorPivot14.coord f j) x)
      (fun j => smoothDense un N (hf j) x)
theorem small_form {f : VectorPivot14.Map I n} (hf : Encoded b f) : Format b (VectorPivot14.small f) := by
  apply format_of;intro α U x v hx hv
  exact Form.all _ (fun j => evalFormat (bounded_slope_form (hf j)) hx hv)
theorem abs_compare {α : Type} {U : Set (α → ℂ)} {f g : α → ℝ} (hf : T b U f) (hg : T b U g) :
    Form b U (fun a => |f a| ≤ |g a|) := by
  have sq {v : α → ℝ} (h : T b U v) : T b U (fun a => v a ^ 2) := by
    simpa only [T,pow_two,Complex.ofReal_mul] using h.mul h
  exact (lt (sq hg) (sq hf)).neg.congr fun _ => not_lt.trans sq_le_sq
theorem dom_form {f : VectorPivot14.Map I n} (hf : Encoded b f) (j : Fin n) : Format b (VectorPivot14.dominant f j) := by
  apply format_of;intro α U x z hx hz
  apply Form.all
  intro k
  apply plugValue (f := fun x => delta 1 (VectorPivot14.coord f k x)) (deltaForm (hf k) 1) hx hz (fun a t => |t| ≤ |delta 1 (VectorPivot14.coord f j (x a)) (z a)|)
  apply plugValue (f := fun x => delta 1 (VectorPivot14.coord f j x)) (deltaForm (hf j) 1) (wv hx) (wv hz) (fun a t => |Local.readV a.2 0| ≤ |t|)
  exact abs_compare (w (fresh b U)) (fresh b _)
theorem pull_test {S : (I → ℝ) → Set (Space 2)} (hf : Format b S) {g : (I → ℝ) → Space 2 → ℝ}
    (hg : SliceGraph b g) : Format b (fun x => {v | chartSwap (g x) v ∈ S x}) := by
  apply format_of;intro α U x v hx hv
  apply plugValue hg hx hv (fun a y => (![v a 0,y] : Space 2) ∈ S (x a))
  exact evalFormat hf (wv hx) (pair_terms (w (hv 0)) (fresh b _))
theorem pull_enc {f : VectorPivot14.Map I n} (hf : Encoded b f) {g : (I → ℝ) → Space 2 → ℝ} (hg : SliceGraph b g) :
    Encoded b (VectorPivot14.pull f g) := by
  intro j α U x v y hx hv hy
  apply plugValue hg hx hv (fun a t => f (x a) (![v a 0,t] : Space 2) j = y a)
  exact hf j (wv hx) (pair_terms (w (hv 0)) (fresh b _)) (w hy)
theorem domain_form {F : (I → ℝ) → Set (Space 2)} (hF : Format b F) {f : VectorPivot14.Map I n} (hf : Encoded b f)
    (j : Fin n) {g : (I → ℝ) → Space 2 → ℝ} (hg : SliceGraph b g) (N : ℕ) :
    Format b (VectorPivot14.domain F f j g N) :=
  (invDom_form (hf j) hg N).conj (pull_test (S := fun x => F x ∩ (VectorPivot14.regular f N x ∩ VectorPivot14.dominant f j x)) (hF.conj ((regular_form hf N).conj (dom_form hf j))) hg)

end EAC.ResultI.Count.HP.Uniform.Tame14
end
