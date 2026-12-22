module
public import TameInverseSheets14
public import SwappedSheets14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.VectorPivot14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14
variable {I : Type} {n : ℕ}
abbrev Map (I : Type) (n : ℕ) := (I → ℝ) → Space 2 → Space n
def coord (f : Map I n) (j : Fin n) (x : I → ℝ) (v : Space 2) := f x v j
abbrev Enc (f : Map I n) := ∀ j, SliceGraph true (coord f j)
def regular (f : Map I n) (N : ℕ) (x : I → ℝ) := ⋂ j : Fin n, smoothLocus N (coord f j) x
def small (f : Map I n) (x : I → ℝ) := {v | ∀ j, |delta 1 (coord f j x) v| ≤ 1}
def dominant (f : Map I n) (j : Fin n) (x : I → ℝ) :=
  {v | ∀ k, |delta 1 (coord f k x) v| ≤ |delta 1 (coord f j x) v|}
theorem regular_form {f : Map I n} (hf : Enc f) (N : ℕ) : Format true (regular f N) := by
  apply format_of;intro α U x v hx hv
  exact (Form.all _ (fun j => evalFormat (smooth_format N (hf j)) hx hv)).congr fun a => by simp [regular]
theorem regular_dense [Fintype I] {f : Map I n} (un : Local.Unary) (hf : Enc f) (N : ℕ) (x) :
    Dense (regular f N x) := dense_iInter_of_isOpen (fun j => smooth_open N (coord f j) x)
      (fun j => smooth_dense un N (hf j) x)
theorem regular_smooth {f : Map I n} {N x v} (h : v ∈ regular f N x) (j) :
    ContDiffAt ℝ N (coord f j x) v :=
  (smooth_correct N _ x).contDiffAt ((smooth_open N _ x).mem_nhds (mem_iInter.mp h j))
theorem small_form {f : Map I n} (hf : Enc f) : Format true (small f) := by
  apply format_of;intro α U x v hx hv
  exact Form.all _ (fun j => evalFormat (bounded_slope_form (hf j)) hx hv)
theorem abs_compare {α : Type} {U : Set (α → ℂ)} {f g : α → ℝ} (hf : T true U f) (hg : T true U g) :
    Form true U (fun a => |f a| ≤ |g a|) := by
  have sq {v : α → ℝ} (h : T true U v) : T true U (fun a => v a ^ 2) := by
    simpa only [T,pow_two,Complex.ofReal_mul] using h.mul h
  exact (lt (sq hg) (sq hf)).neg.congr fun _ => not_lt.trans sq_le_sq
theorem dom_form {f : Map I n} (hf : Enc f) (j : Fin n) : Format true (dominant f j) := by
  apply format_of;intro α U x z hx hz
  apply Form.all
  intro k
  apply plugValue (f := fun x => delta 1 (coord f k x)) (deltaForm (hf k) 1) hx hz (fun a t => |t| ≤ |delta 1 (coord f j (x a)) (z a)|)
  apply plugValue (f := fun x => delta 1 (coord f j x)) (deltaForm (hf j) 1) (wv hx) (wv hz) (fun a t => |Local.readV a.2 0| ≤ |t|)
  exact abs_compare (w (fresh true U)) (fresh true _)
theorem pull_test {S : (I → ℝ) → Set (Space 2)} (hf : Format true S) {g : (I → ℝ) → Space 2 → ℝ}
    (hg : SliceGraph true g) : Format true (fun x => {v | chartSwap (g x) v ∈ S x}) := by
  apply format_of;intro α U x v hx hv
  apply plugValue hg hx hv (fun a y => (![v a 0,y] : Space 2) ∈ S (x a))
  exact evalFormat hf (wv hx) (pair_terms (w (hv 0)) (fresh true _))
def pull (f : Map I n) (g : (I → ℝ) → Space 2 → ℝ) : Map I n := fun x v => f x (chartSwap (g x) v)
theorem pull_enc {f : Map I n} (hf : Enc f) {g : (I → ℝ) → Space 2 → ℝ} (hg : SliceGraph true g) :
    Enc (pull f g) := by
  intro j α U x v y hx hv hy
  apply plugValue hg hx hv (fun a t => f (x a) (![v a 0,t] : Space 2) j = y a)
  exact hf j (wv hx) (pair_terms (w (hv 0)) (fresh true _)) (w hy)
def domain (F : (I → ℝ) → Set (Space 2)) (f : Map I n) (j : Fin n) (g : (I → ℝ) → Space 2 → ℝ)
    (N : ℕ) (x : I → ℝ) := invDom (coord f j) g N x ∩ {v | chartSwap (g x) v ∈
        F x ∩ (regular f N x ∩ dominant f j x)}
theorem domain_form {F : (I → ℝ) → Set (Space 2)} (hF : Format true F) {f : Map I n} (hf : Enc f)
    (j : Fin n) {g : (I → ℝ) → Space 2 → ℝ} (hg : SliceGraph true g) (N : ℕ) :
    Format true (domain F f j g N) :=
  (invDom_form (hf j) hg N).conj (pull_test (S := fun x => F x ∩ (regular f N x ∩ dominant f j x)) (hF.conj ((regular_form hf N).conj (dom_form hf j))) hg)
theorem box_source {f : Map I n} {F j g N x v} (h : v ∈ domain F f j g N x) : inBox v := by
  have z := h.1.1
  have eqf := h.1.2.2.2
  change coord f j x (chartSwap (g x) v) = v 1 at eqf
  intro k;fin_cases k
  · exact z 1
  change |v 1| ≤ 1
  rw [← eqf]
  exact z 0
theorem good_germs {F : (I → ℝ) → Set (Space 2)} {f : Map I n} {j g N x}
    (hN : 0 < N) {D : Set (Space 2)} (hd : D ⊆ domain F f j g N x) {v : Space 2} (hv : v ∈ D)
    (hs : ContinuousWithinAt (g x) D v) :
    ∀ k, ∃ h : Space 2 → ℝ, ContDiffAt ℝ N h v ∧ (fun w => pull f g x w k) =ᶠ[𝓝[D] v] h ∧
      |SurfaceSigns.part h v 1| ≤ 1 := by
  let z := chartSwap (g x) v
  have A := hd hv
  have hreg : z ∈ regular f N x := A.2.2.1
  have dd (k) := regular_smooth hreg k
  have pos : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN.ne'
  have derivs (k) := delta_eq_part ((dd k).differentiableAt pos) 1
  have big : 1 ≤ |SurfaceSigns.part (coord f j x) z 1| := by
    rw [← derivs];exact (lt_of_not_ge (show ¬|delta 1 (coord f j x) z| ≤ 1 from A.1.2.2.1)).le
  have maxj (k) : |SurfaceSigns.part (coord f k x) z 1| ≤ |SurfaceSigns.part (coord f j x) z 1| := by
    rw [← derivs,← derivs];exact A.2.2.2 k
  have eqs (w) (hw : w ∈ D) : coord f j x (chartSwap (g x) w) = w 1 := (hd hw).1.2.2.2
  obtain ⟨H,hH⟩ := selector_vector_germs hN hv hs eqs (dd j) big dd maxj
  exact fun k => ⟨H k,hH k⟩
end EAC.ResultI.Count.HP.Uniform.VectorPivot14
end
