module

public import Minkowski50.Attain
public import Minkowski50.SplitCube
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Minkowski50.RoundLink

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat s} {W : Matrix (Fin r) (Fin s) ℝ}

open MeasureTheory UnitAddTorus

open Inhomogeneous.Cert

def Inside (A : Mat n) := ∀ p : Pack n, 0 < p.k → p.k < n → 1 < gram A p

abbrev Induct (n : ℕ) := ∀ i, 0 < i → i < n → Basic stableCases i

lemma unimod_sq (h : |A.det| = 1) : A.det^2 = 1 := by rw [←sq_abs,h,one_pow]

lemma Link.split (h : Link A B C W) (ha : Stable A) (hr : 0 < r) (hs : 0 < s)
    (hb : B.det^2 ≤ 1) (ih : Induct n) :
    Split stableCases n (short (dual A)) (n-12*M A) (Cubic A) := by
  have hd := det_abs_ne ha.1
  have hl := h.lower_B hd (stable_lower ha)
  have hb' : B.det^2 = 1 := le_antisymm hb (by simpa using hl (whole r))
  have hc' : C.det^2 = 1 := by
    have he := h.det
    rw [unimod_sq ha.1,hb',one_mul] at he
    exact he.symm
  have hb₀ := stable_of_lower (det_vol_one hb') hl
  have hl' := h.lower_C hd (stable_lower ha) hb'
  have hc₀ := stable_of_lower (det_vol_one hc') hl'
  have be : stableCases r (short (dual B)) (r-12*M B) (Cubic B) := ⟨B,hb₀,rfl,rfl,Iff.rfl⟩
  have ce : stableCases s (short (dual C)) (s-12*M C) (Cubic C) := ⟨C,hc₀,rfl,rfl,Iff.rfl⟩
  have hcard := h.card
  have he : (r:ℝ)+s=n := by exact_mod_cast hcard
  refine ⟨r,s,_,_,_,_,_,_,hr,by omega,hs,by omega,be,ce,h.dual_min_le hd hs,?_,?_⟩
  · linarith [h.bound hd]
  · intro hm hB hC
    refine h.cubic hd ?_ (hl'.short hs) hB hC
    have bi := (ih r hr (by omega) _ _ _ be).1
    have ci := (ih s hs (by omega) _ _ _ ce).1
    linarith

lemma boundary (ha : Stable A) (h : ¬ Inside A) (ih : Induct n) :
    Split stableCases n (short (dual A)) (n-12*M A) (Cubic A) := by
  unfold Inside at h
  push Not at h
  obtain ⟨p,hp,hp',hm⟩ := h
  obtain ⟨B,C,W,h',_,hv⟩ := split_pack (det_abs_ne ha.1) p.z p.full hp'
    (Nat.add_sub_of_le hp'.le)
  exact h'.split ha hp (by omega) (hv.trans hm) ih

def InsideInput : Prop := ∀ n, 1 < n → n ≤ 50 → Induct n → ∀ (A : Mat n), Stable A → Inside A →
    ∀ a, a ≤ short (dual A) → Optimal stableCases n a (n-12*M A) →
      Interior stableCases n (short (dual A)) (n-12*M A)

theorem step_of_inside (hi : InsideInput) : StepInput := by
  rintro n hn hn' ih a _ _ e ⟨A,ha,rfl,rfl,he⟩ hl hm
  by_cases h : Inside A
  · exact Or.inr (hi n hn hn' ih A ha h a hl hm)
  · rw [propext he]
    exact Or.inl (boundary ha h ih)

end Inhomogeneous.Frame
end

namespace Inhomogeneous
theorem product50_of_inside (h : Frame.InsideInput) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_step (Frame.step_of_inside h)
end Inhomogeneous
