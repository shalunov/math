module
public import HorizontalCapture14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns
variable {I : Type} {r B : ℕ}

def large (h : (I → ℝ) → Space 2 → ℝ) (d : Option I → ℝ) (t y : ℝ) :=
  unit t ∧ unit y ∧ (d none)^2 < dx (h (d ∘ some)) t y ^ 2

theorem large_rel {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false h) :
    Rel false (large h) := by
  intro α U d t y hd ht hy
  refine (unit_form ht).conj ((unit_form hy).conj ?_)
  apply plug_dx hf (x := fun a => d a ∘ some) (fun i => hd (some i)) ht hy
    (fun a v => d a none ^ 2 < v ^ 2)
  exact lt (sq_term (w (hd none))) (sq_term (fresh false U))

theorem separation (S : Finset ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x-y| := by
  classical
  let E := insert 1 ((S ×ˢ S).image (fun z => if z.1=z.2 then 1 else |z.1-z.2|))
  have ne : E.Nonempty := Finset.insert_nonempty _ _
  refine ⟨E.min' ne,?_,?_⟩
  · have h := E.min'_mem ne
    rcases Finset.mem_insert.mp h with he|h
    · rw [he];norm_num
    obtain ⟨z,_,he⟩ := Finset.mem_image.mp h
    rw [← he]
    split
    · norm_num
    exact abs_pos.mpr (sub_ne_zero.mpr ‹_›)
  intro x hx y hy hn
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,by simp [hn]⟩

/-- Uniformly few vertical fibers can have unbounded horizontal derivative.
Proof uses high-threshold marked charts plus quantitative horizontal collapse,
not compactness of an open fiber and not a C^r uniformization axiom. -/
theorem exceptional [Fintype I] {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false h)
    {M : ℝ} (hb : ∀ x t y, unit t → unit y → |h x ![t,y]| ≤ 1)
    (hd : ∀ x t y, unit t → unit y → DifferentiableAt ℝ (h x) ![t,y])
    (hy : ∀ x t y, unit t → unit y → |dy (h x) t y| ≤ M) :
    ∃ K : ℕ, ∀ x, Size (fun t => unit t ∧ ¬ BddAbove (sizes (h x) t)) K := by
  classical
  let H (d : Option I → ℝ) := h (d ∘ some)
  have hH : SliceGraph false H := by
    intro α U d z y hm hz hy'
    exact hf (x := fun a => d a ∘ some) (fun i => hm (some i)) hz hy'
  obtain ⟨K,B,chart⟩ := marked_curves scalar_false (large_rel hf) (f := H) hH (r := 1)
    (fun d t y hp => ⟨abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2.le⟩,
      abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2.le⟩,hb _ _ _ hp.1 hp.2.1⟩)
  refine ⟨K,fun x S hS => ?_⟩
  obtain ⟨δ,hδ,sep⟩ := separation S
  let C := B*(1+M)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hy x (1/2) (1/2) (by norm_num [unit]) (by norm_num [unit]))
  have hC : 0 ≤ C := by dsimp [C];positivity
  let L := (2*C+1)/δ
  have hL : 0 < L := by dsimp [L];positivity
  have cutting : C < L*(δ/2) := by dsimp [L];field_simp;linarith
  let d := Exact14.field x L
  obtain ⟨D,hD⟩ := chart d
  have get (t : S) : ∃ i a, unit a ∧ (D i).val 0 0 a = t.val ∧
      ∀ s, unit s → large h d ((D i).val 0 0 s) ((D i).val 1 0 s) ∧
          h x (HPt (D i) s) = (D i).val 2 0 s := by
    obtain ⟨ht,hh⟩ := hS t t.2
    have ex : ∃ y, large h d t y := by
      by_contra hn
      apply hh
      refine ⟨L^2,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact le_of_not_gt (fun e => hn ⟨y,ht,hy,e⟩)
    exact hD t ⟨ht.1.le,ht.2.le⟩ ex
  choose i a ha ea hi using get
  have inj : Function.Injective i := by
    intro t u eqi
    by_contra hneq
    let D' := D (i t)
    have bound (s) (hs : unit s) : |D'.val 0 1 s| ≤ δ/2 := by
      obtain ⟨⟨ht,hv,largeval⟩,_⟩ := hi t s hs
      change L^2 < dx (h x) (D'.val 0 0 s) (D'.val 1 0 s)^2 at largeval
      let v := dx (h x) (D'.val 0 0 s) (D'.val 1 0 s)
      have large' : L < |v| := by nlinarith only [largeval,sq_abs v,abs_nonneg v,hL]
      have bd := capture_bound D' (by decide) (h x) hs (hd _ _ _ ht hv) (fun z hz => (hi t z hz).2)
        (hy _ _ _ ht hv)
      rw [abs_mul] at bd
      change |D'.val 0 1 s| * |v| ≤ C at bd
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_left large'.le (abs_nonneg (D'.val 0 1 s)),
        mul_lt_mul_of_pos_right hn hL]
    have deriv (s : ℝ) (hs : unit s) : HasDerivAt (D'.val 0 0) (D'.val 0 1 s) s :=
      (D'.2 0).diff 0 (by decide) s ⟨hs.1,hs.2.trans (by norm_num)⟩
    have H := (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (deriv s hs).differentiableAt)
      (fun s hs => (by rw [(deriv s hs).deriv, Real.norm_eq_abs];exact bound s hs : ‖_root_.deriv _ s‖ ≤ δ/2))
      (ha t) (ha u)
    have et : D'.val 0 0 (a t) = t.val := ea t
    have eu : D'.val 0 0 (a u) = u.val := by dsimp [D'];rw [eqi];exact ea u
    rw [et,eu,Real.norm_eq_abs,Real.norm_eq_abs] at H
    have hab : |a u-a t| ≤ 1 := abs_le.mpr ⟨by linarith [(ha u).1,(ha t).2],
      by linarith [(ha u).2,(ha t).1]⟩
    have hl := sep u u.2 t t.2 (fun e => hneq (Subtype.ext e.symm))
    linarith [mul_le_mul_of_nonneg_left hab (show 0 ≤ δ/2 by positivity)]
  simpa using Fintype.card_le_of_injective i inj
end EAC.ResultI.Count.HP.Uniform.Capture14
end
