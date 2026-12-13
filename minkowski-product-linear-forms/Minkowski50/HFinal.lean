module

public import Minkowski50.HNProp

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

open Real Inhomogeneous.Cert
variable {A : Mat n} {B : Mat r} {C : Mat s} {W : Matrix (Fin r) (Fin s) ℝ}


def Fiber (A : Mat n) :=
    ∃ (r : ℕ) (B : Mat r) (C : Mat 1) (W : Matrix (Fin r) (Fin 1) ℝ) (_ : Link A B C W),
        (dual C).det^2 = short (dual A) ∧
        M A + M A/n ≤ M B + C.det^2/6

lemma dual_det_sq (A : Mat n) : (dual A).det^2 = (A.det^2)⁻¹ := by
  rw [dual,Matrix.det_transpose,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,inv_pow]

lemma Link.fiber_data {D : Mat 1} {V : Matrix (Fin r) (Fin 1) ℝ}
    (h : Link A B D V) (hn : 1<n) (ha : Stable A) (hi : Inside A)
    (he : (dual D).det^2 = short (dual A)) :
    B.det^2 = short (dual A) ∧ 1 < B.det^2 ∧ D.det^2 = (B.det^2)⁻¹ ∧
    3 * B.det^2 / 4 ≤ short (dual B) ∧ Lower B := by
  have hv := det_abs_ne ha.1
  have hcard := h.card
  have hd : D.det^2 = (B.det^2)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (h.det.symm.trans (unimod_sq ha.1))).symm
  have hc : B.det^2 = short (dual A) := by rwa [dual_det_sq, hd, inv_inv] at he
  obtain ⟨p,hp,hg⟩ := h.child_B hv (whole r)
  change p.k = r at hp
  rw [gram_whole] at hg
  have hB : 1 < B.det^2 := hg ▸ hi p (by omega) (by omega)
  have hq := (h.flip hv).quotient (by omega) (dual_ne hv)
  exact ⟨hc,hB,hd,by rw [he] at hq;linarith,h.lower_B hv (stable_lower ha)⟩

lemma arithmetic_interior {x u c : ℝ} (hn : 1 < n) (hc : 1 < c)
    (h : x + x/n ≤ u + c⁻¹/6) (hl : 12*u ≤ ((n:ℝ)-1)-1+c) :
    c < 2 → 0 < (n:ℝ) - 12*x := by
  intro hlt
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : c + 2*c⁻¹ < 3 := by
    have hc' : 0 < c := by linarith
    field_simp
    nlinarith
  by_contra! hh
  have hx : 1 ≤ 12*(x/n) := by
    rw [←mul_div_assoc, le_div_iff₀ hN]
    linarith
  linarith

lemma arithmetic_profile {x u c t m : ℝ} (hn : 1 < n)
    (h : x + x/n ≤ u + c⁻¹/6)
    (hl : 12*u ≤ (n:ℝ)-1 + (1+t)*log c/2 - t*m) :
    ((n:ℝ)+1)*(n-12*x) ≥ n*bound c t m := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx := mul_le_mul_of_nonneg_left h hN.le
  rw [mul_add, mul_div_cancel₀ _ hN.ne'] at hx
  unfold bound
  rw [div_eq_mul_inv 2 c]
  linarith [mul_le_mul_of_nonneg_left hl hN.le]

theorem interior_fiber (hn : 1<n) (ha : Stable A) (hi : Inside A) (ih : Induct n)
    (hf : Fiber A) : Interior stableCases n (short (dual A)) (n-12*M A) := by
  obtain ⟨r,B,D,V,h,he,hm⟩ := hf
  obtain ⟨hc,hB,hd,hs,hl⟩ := h.fiber_data hn ha hi he
  have hcard := h.card
  have hr : 0 < r := by omega
  have iB : AllBasic r := fun j hj hj' => ih _ hj (by omega)
  have hab : Above B 1 := fun p => by rw [one_pow];exact hl p
  obtain ⟨hu,k,E,t,hk,hk',ht,hp,hp',hE,he',hx⟩ := profile hr
    (h.invert (det_abs_ne ha.1)).1 le_rfl hab iB
  have hnr : (r:ℝ) = n-1 := by
    have hh : (r:ℝ)+1=n := by exact_mod_cast hcard
    linarith
  rw [hnr] at hu hx
  rw [hd] at hm
  rw [←hc]
  refine ⟨arithmetic_interior hn hB hm hu,k,t,_,_,Cubic E,hk,by omega,ht,
    by rw [show n-1=r by omega];exact hp,hp',?_,⟨E,hE,rfl,rfl,Iff.rfl⟩,
    arithmetic_profile hn hm hx⟩
  rw [show 3 * B.det^2 * t / 4 = t * (3 * B.det^2 / 4) by ring]
  exact (mul_le_mul_of_nonneg_left hs (zero_le_one.trans ht)).trans he'

def FiberInput : Prop := ∀ n, 1 < n → n ≤ 50 → ∀ (A : Mat n), Stable A → Inside A →
    ∀ a, a ≤ short (dual A) → Optimal stableCases n a (n-12*M A) → Fiber A

theorem inside_of_fiber (hf : FiberInput) : InsideInput :=
  fun n hn hn' ih A ha hi a hl hm => interior_fiber hn ha hi ih (hf n hn hn' A ha hi a hl hm)

end Inhomogeneous.Frame
end

namespace Inhomogeneous
theorem product50_of_fiber (h : Frame.FiberInput) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_inside (Frame.inside_of_fiber h)
end Inhomogeneous
