module
public import StrictTropDetect14
public import Mathlib.RingTheory.Localization.Integer
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.StrictCone
variable {n k : ℕ} {W : Set (Point n)}

/-- A constant toric image has no dominant coordinate. -/
theorem const_not_one {S : Set α} {F : α → Vec k} {c : Vec k}
    (hc : ∀ x ∈ S, F x = c) : ¬ AtLeast S F 1 := by
  rintro ⟨s,hs⟩
  have h := hs (fun z => z 0 - c (s 0)) ((Poly.x 0).sub (Poly.c _))
    (fun x hx => by simp [hc x hx]) (fun _ => c (s 0)+1)
  simpa using h

/-- The defect bound excludes all rays being contained in the same line. -/
theorem two_curve_weights {W V : Set (Point 3)} {R : Point 3 → Prop}
    (h : FiberModel V R W) :
    ∃ u ∈ Trop W, u ≠ 0 ∧ ∃ v ∈ Trop W, ¬ ∃ t : ℝ, v = t • u := by
  classical
  obtain ⟨u,hu,hn⟩ := positive_tropical_weight h.closed h.irred h.codim.1
  obtain ⟨A,hA,_,hk⟩ := regular_curve_point h.closed h.codim.2 hu hn
  refine ⟨u,hu,hn,?_⟩
  by_contra! hh
  have hzero (j : Fin 2) (v) (hv : v ∈ Trop W) : wt (A j) v = 0 :=
    ((hk v).mpr (hh v hv)) j
  choose c hc using fun j => (constant_iff_trop_annihilator h.closed h.irred h.codim.2 (A j)).mpr (hzero j)
  have he : ∀ p ∈ W, monMap A p.2 = c := fun p hp => funext fun j => hc j p hp
  exact const_not_one he (h.defect 2 (by decide) (by decide) A hA)

theorem rational_weight (hc : ClosedG W) (hd : ¬ AtLeast W Prod.snd 2)
    {v : Fin n → ℝ} (hv : v ∈ Trop W) (hn : v ≠ 0) :
    ∃ q : Fin n → ℚ, ∃ t : ℝ, t ≠ 0 ∧ ∀ i, v i = t * (q i : ℝ) := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  have one (i : Fin n) : ∃ a : ℚ, v i = v j * (a:ℝ) := by
    by_cases hi : j = i
    · subst i; exact ⟨1,by simp⟩
    obtain ⟨S,hS⟩ := curve_slopes hc hd hi
    obtain ⟨a,_,he⟩ := hS v hv hj
    exact ⟨a,he.trans (mul_comm ..)⟩
  choose q hq using one
  exact ⟨q,v j,hj,hq⟩

theorem integral_weight (hc : ClosedG W) (hd : ¬ AtLeast W Prod.snd 2)
    {v : Fin n → ℝ} (hv : v ∈ Trop W) (hn : v ≠ 0) :
    ∃ a : Row n, ∃ t : ℝ, t ≠ 0 ∧ ∀ i, v i = t * (a i : ℝ) := by
  obtain ⟨q,t,ht,hq⟩ := rational_weight hc hd hv hn
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose a ha using h
  have nz : (d : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have nz' : ((d:ℤ):ℝ) ≠ 0 := by exact_mod_cast nz
  refine ⟨a,t / (d:ℤ),div_ne_zero ht nz',?_⟩
  intro i
  have H : (a i : ℚ) = ((d:ℤ):ℚ) * q i := by simpa [zsmul_eq_mul] using ha i
  have e : (a i : ℝ) = ((d:ℤ):ℝ) * (q i : ℝ) := by exact_mod_cast H
  rw [e,hq i]
  field_simp

end EAC.ResultI.StrictCone
end
