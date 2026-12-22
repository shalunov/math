module
public import Enumeration13
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Ruled
open Geo

def ray (neg : Bool) (t : ℝ) := if neg then -(t/(1-t)) else t/(1-t)

theorem ray_term {α : Type} {U : Set (α → ℂ)} {b : Bool} {t : α → ℝ}
    (neg : Bool) (ht : T b U t) : T b U (fun a => ray neg (t a)) := by
  let h := div ht (sub (c 1) ht)
  cases neg
  · simpa only [ray,Bool.false_eq_true,↓reduceIte] using h
  simpa [ray] using sub (c 0) h

private theorem positive_ray {x : ℝ} (hx : 0 ≤ x) :
    ∃ t ∈ Icc (0 : ℝ) 1, t/(1-t) = x := by
  have hp : 0 < 1 + x := by linarith
  let t := x/(1+x)
  have ht : t < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨t,⟨div_nonneg hx hp.le,ht.le⟩,?_⟩
  have he : 1-t = 1/(1+x) := by unfold t; field_simp; ring
  rw [he]
  unfold t
  field_simp

theorem ray_covers (x : ℝ) : ∃ s t, t ∈ Icc (0 : ℝ) 1 ∧ ray s t = x := by
  rcases le_total 0 x with h|h
  · obtain ⟨t,ht,he⟩ := positive_ray h
    exact ⟨false,t,ht,by simpa [ray] using he⟩
  obtain ⟨t,ht,he⟩ := positive_ray (neg_nonneg.mpr h)
  exact ⟨true,t,ht,by simp [ray,he]⟩

variable {I : Type} [Fintype I] {b : Bool} {n : ℕ} {F : (I → ℝ) → Set (Space n)}

/-- A stronger output than jets for a subsequent definable map: all coordinates
are synchronized values of one *definable* curve with a compact scalar
parameter. The maps need not themselves have bounded range. -/
def ParamCurves (b : Bool) {I : Type} {n : ℕ} (F : (I → ℝ) → Set (Space n)) :=
  ∃ K : ℕ, ∃ f : Fin K → (I → ℝ) → ℝ → Space n, (∀ k, Curve b (f k)) ∧
    ∀ x, DimLE 1 (F x) → ∀ z ∈ F x, ∃ k t, t ∈ Icc (0:ℝ) 1 ∧ f k x t = z

theorem thin_curves (u : Scalar b) (hf : Format b F) (j : Fin n) :
    ∃ K : ℕ, ∃ f : Fin K → (I → ℝ) → ℝ → Space n, (∀ k, Curve b (f k)) ∧
      ∀ x z, z ∈ F x → ¬ thick F j x (z j) →
        ∃ k t, t ∈ Icc (0:ℝ) 1 ∧ f k x t = z := by
  classical
  choose K hK using fun i => parameter_bound u (R := pair F j i) (pair_form hf j i)
  choose g hg he using fun i => ranks (K i) (R := pair F j i) (pair_form hf j i)
  let J := Bool × (∀ i, Fin (K i))
  let e := Fintype.equivFin J
  let f := fun (k : J) (x : I → ℝ) (t : ℝ) (i : Fin n) => g i (k.2 i) x (ray k.1 t)
  refine ⟨Fintype.card J,fun k => f (e.symm k),?_,?_⟩
  · intro k i α U x t y hx ht hy
    exact hg i _ hx (ray_term _ ht) hy
  intro x z hz hn
  have H (i : Fin n) : ∃ k, g i k x (z j) = z i := by
    apply he
    · exact hK i _ _ (not_nonempty_iff_eq_empty.mp fun h' => hn ⟨i,h'⟩)
    exact ⟨z,hz,rfl,rfl⟩
  choose k hk using H
  obtain ⟨s,t,ht,et⟩ := ray_covers (z j)
  refine ⟨e (s,k),t,ht,?_⟩
  funext i
  simpa [f,e.symm_apply_apply,et] using hk i

theorem exceptional_curves (u : Scalar b) (hf : Format b F) :
    ∃ K : ℕ, ∃ f : Fin K → (I → ℝ) → ℝ → Space n, (∀ k, Curve b (f k)) ∧
      ∀ x, DimLE 1 (F x) → ∀ z, (∀ j, thick F j x (z j)) →
        ∃ k t, t ∈ Icc (0:ℝ) 1 ∧ f k x t = z := by
  classical
  choose K hK using fun j => u (P := thick F j) (thick_form hf j)
  choose g hg he using fun j => ranks (K j) (b := b) (R := fun x _ y => thick F j x y)
    (fun hx _ hy => thick_form hf j hx hy)
  let J := ∀ j, Fin (K j)
  let e := Fintype.equivFin J
  let f := fun (k : J) (x : I → ℝ) (_ : ℝ) (j : Fin n) => g j (k j) x 0
  refine ⟨Fintype.card J,fun k => f (e.symm k),?_,?_⟩
  · intro k i α U x t y hx ht hy
    exact hg i _ hx (c 0) hy
  intro x hd z hz
  choose k hk using fun j => he j x 0 (hK j x (thick_empty u hf hd j)) (z j) (hz j)
  refine ⟨e k,0,by simp,?_⟩
  funext j
  simpa [f] using hk j

/-- No compactness of the input curves or bounds on their coefficients.
The number and the formulas of the output curves are fixed *before* x. -/
theorem param_curves (u : Scalar b) (hf : Format b F) : ParamCurves b F := by
  classical
  choose L f hf' hc using fun j => thin_curves u hf j
  obtain ⟨M,g,hg,hg'⟩ := exceptional_curves u hf
  let J := (Σ j : Fin n, Fin (L j)) ⊕ Fin M
  let e := Fintype.equivFin J
  let q : J → (I → ℝ) → ℝ → Space n := Sum.elim (fun s => f s.1 s.2) g
  refine ⟨Fintype.card J,fun i => q (e.symm i),?_,?_⟩
  · intro i
    change Curve b (q (e.symm i))
    rcases h : e.symm i with s|s
    · exact hf' s.1 s.2
    exact hg s
  intro x hd z hz
  by_cases hh : ∀ j, thick F j x (z j)
  · obtain ⟨k,t,ht,et⟩ := hg' _ hd _ hh
    exact ⟨e (.inr k),t,ht,by simpa [q] using et⟩
  obtain ⟨j,hj⟩ := not_forall.mp hh
  obtain ⟨k,t,ht,et⟩ := hc j x z hz hj
  exact ⟨e (.inl ⟨j,k⟩),t,ht,by simpa [q] using et⟩
end EAC.ResultI.Count.HP.Uniform.Ruled
end
