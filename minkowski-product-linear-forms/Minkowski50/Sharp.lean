module

public import Minkowski50.FastFinish

@[expose] public section

open Matrix Finset
namespace Inhomogeneous
noncomputable section
open Inhomogeneous.Frame Inhomogeneous.Cert
variable {n : ℕ} {A : Mat n} {c : Vec n}

lemma complete_geometry : Geometry stableCases :=
  ⟨geometry_base,Frame.compact,Frame.step_of_inside (Frame.inside_of_fiber Frame.fullFiber)⟩

theorem stable_moment50 (hn : 0 < n) (hn' : n ≤ 50) (ha : Stable A) :
    M A ≤ n / 12 ∧ ((n:ℝ)/12 ≤ M A → Cubic A) := by
  have h := Cert.moment_bound50 complete_geometry
    (spectral_of_plan spectralCertificate hermite50 smooth_all slab_all tail_all) hn hn'
    (short (dual A)) (n-12*M A) (Cubic A) ⟨A,ha,rfl,rfl,Iff.rfl⟩
  exact ⟨by linarith [h.1],fun hm => h.2 (by linarith)⟩

lemma stable_far50 (hn : 0 < n) (hn' : n ≤ 50) (ha : Stable A)
    (h : Far A c) : ZMat A ∧ ZVec (c - Half n) := by
  have hc : Cubic A := by
    apply stableCover_of_stableMom (fun _ ha' => (stable_moment50 hn hn' ha').2) A ha c
    intro z hz
    by_contra! he
    exact (product_lt_of_sq_lt _ he).not_ge (h z hz)
  obtain ⟨U,hu,hd,hO⟩ := hc
  have hb : Uni U := ⟨rfl,hu,by rw [vol_sq, ←sq_abs,hd,one_pow]⟩
  have hf := h.change hu
  obtain ⟨z,hz,he⟩ := far_center _ _ hO hf
  have ht := hf.translate hz
  rw [he] at ht
  obtain ⟨ho,hq⟩ := far_rotated _ hO ht
  constructor
  · have hU : ZMat (A*U*back U) := (show Frame.Z (A*U) from ho).mul hb.backwards.z
    rwa [Matrix.mul_assoc,hb.rightInv,Matrix.mul_one] at hU
  · have hx := (ho.act hz).add hq
    rw [←he, add_sub,add_sub_cancel] at hx
    exact hx

lemma half_int (a b : ℤ) : (1:ℝ)/2 ≤ |(a:ℝ) + 1/2 - b| := by
  rcases le_or_gt b a with hl|hl
  · refine le_trans ?_ (le_abs_self _)
    linarith [show (b:ℝ) ≤ a by exact_mod_cast hl]
  · refine le_trans ?_ (neg_le_abs _)
    have ht : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith

lemma far_standard (ha : ZMat A) (hc : ZVec (c - Half n)) : Far A c := by
  intro x hx
  have he : (1:ℝ)/2^n = ∏ _ : Fin n, (1:ℝ)/2 := by simp
  rw [he]
  apply Finset.prod_le_prod₀ (fun i _ => by norm_num)
  intro i _
  obtain ⟨a,ha'⟩ := hc i
  obtain ⟨b,hb⟩ := ha.act hx i
  change c i - 1/2 = (a:ℝ) at ha'
  rw [Pi.sub_apply,hb,show c i = (a:ℝ)+1/2 by linarith]
  exact half_int a b
end
end Inhomogeneous
open Matrix Finset
namespace Inhomogeneous
noncomputable section
open Inhomogeneous.Frame Inhomogeneous.Cert
variable {n : ℕ} {A : Mat n} {c : Vec n}

lemma cube_moment_lower (ha : Cubic A) : (n:ℝ)/12 ≤ M A := by
  obtain ⟨U,hu,hd,hO⟩ := ha
  have hb : Uni U := ⟨rfl,hu,by rw [vol_sq,←sq_abs,hd,one_pow]⟩
  have hx : (n:ℝ)/4 ≤ q A (U *ᵥ Half n) := by
    apply le_q;intro z hz
    let y := back U *ᵥ z
    have hy : ZVec y := (show ZMat (back U) from hb.backwards.z).act hz
    have he : z = U *ᵥ y := by unfold y;rw [Matrix.mulVec_mulVec,hb.rightInv,Matrix.one_mulVec]
    rw [he,←Matrix.mulVec_sub,Matrix.mulVec_mulVec,squared,ortho_sq _ hO]
    rw [←sq_quarter (x:=Half n) (fun i => by norm_num [Half])]
    apply Finset.sum_le_sum;intro i _
    obtain ⟨b,h⟩ := hy i
    rw [sq_le_sq,Pi.sub_apply,h]
    simpa [Half] using (half_int 0 b)
  have ht := Q_le_three_M A (circle (U *ᵥ Half n))
  rw [Q_circle] at ht
  linarith

/-- The second-moment maximum among stable lattices, with equality classification. -/
theorem stable_sharp50 (hn : 0 < n) (hn' : n ≤ 50) (ha : Stable A) :
    M A ≤ n / 12 ∧ (M A = n / 12 ↔ Cubic A) := by
  obtain ⟨h₁,h₂⟩ := stable_moment50 hn hn' ha
  exact ⟨h₁,fun h => h₂ h.ge,fun h => le_antisymm h₁ (cube_moment_lower h)⟩

end
end Inhomogeneous
open Matrix Finset
namespace Inhomogeneous
noncomputable section
open Inhomogeneous.Frame Inhomogeneous.Cert
variable {n : ℕ} {A : Mat n} {c : Vec n}

def Extremal (A : Mat n) (c : Vec n) : Prop :=
  ∀ x, ZVec x → |A.det| / 2^n ≤ ProdErr A c x

lemma extremal_syntax :
    (∀ x : Fin n → ℤ, |A.det| / 2^n ≤
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i|) ↔ Extremal A c := by
  constructor
  · intro h v hv
    choose x hx using hv
    simpa only [ProdErr, Matrix.mulVec, dotProduct, Pi.sub_apply, hx, abs_sub_comm] using h x
  · intro h x
    simpa only [ProdErr, Matrix.mulVec, dotProduct, Pi.sub_apply, abs_sub_comm] using
      h (fun i => (x i : ℝ)) (fun i => ⟨x i,rfl⟩)

lemma extremal_scale (d : Vec n) (hd : ∀ i, 0 < d i)
    (he : |(diagonal d * A).det| = 1) :
    Extremal A c ↔ Far (diagonal d * A) (diagonal d *ᵥ c) := by
  let p := ∏ i, d i
  have hp : 0 < p := Finset.prod_pos fun i _ => hd i
  have hh : p * |A.det| = 1 := by
    rw [det_mul,det_diagonal,abs_mul,abs_of_pos hp] at he
    exact he
  have ho (v : Vec n) :
      ProdErr (diagonal d * A) (diagonal d *ᵥ c) v = p * ProdErr A c v := by
    unfold ProdErr p
    rw [←Matrix.mulVec_mulVec, ←Matrix.mulVec_sub,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [mulVec_diagonal,abs_mul,abs_of_pos (hd i)])
  constructor
  · intro h v hv
    rw [ho,←hh,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h v hv) hp.le
  · intro h v hv
    have hx := h v hv
    rw [ho,←hh,mul_div_assoc] at hx
    exact (mul_le_mul_iff_right₀ hp).mp hx

lemma stable_scale (hn : 0 < n) (ha : A.det ≠ 0) :
    ∃ d : Vec n, (∀ i, 0 < d i) ∧ Stable (diagonal d * A) := by
  let j : Fin n := ⟨0,hn⟩
  let d : Vec n := fun i => if i = j then |A.det|⁻¹ else 1
  have hd : ∀ i, 0 < d i := by
    intro i
    by_cases hi : i=j <;> simp [d,hi,ha]
  have hp : (∏ i, d i) = |A.det|⁻¹ := by simp [d]
  have he : |(diagonal d * A).det| = 1 := by
    rw [det_mul, det_diagonal, abs_mul, hp, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr ha)]
  obtain ⟨f,hf,_,hs⟩ := Frame.stable_translate hn he
  rw [← Matrix.mul_assoc,Matrix.diagonal_mul_diagonal] at hs
  exact ⟨_,fun i => mul_pos (hf i) (hd i),hs⟩

/-- Equality occurs exactly when positive row scalings turn the coefficient matrix into
a unimodular integral matrix and every constant into an integer plus one half. -/
theorem equality50 (hn : 0 < n) (hn' : n ≤ 50) (ha : A.det ≠ 0) (c : Fin n → ℝ) :
    (∀ x : Fin n → ℤ, |A.det| / 2^n ≤ ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i|) ↔
      ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ |(diagonal d * A).det| = 1 ∧
      (∀ i j, ∃ k : ℤ, d i * A i j = k) ∧ (∀ i, ∃ k : ℤ, d i * c i = (k:ℝ) + 1/2) := by
  rw [extremal_syntax]
  constructor
  · intro h
    obtain ⟨d,hd,hs⟩ := stable_scale hn ha
    obtain ⟨hZ,hc⟩ := stable_far50 hn hn' hs ((extremal_scale d hd hs.1).mp h)
    refine ⟨d,hd,hs.1,fun i j => by simpa using hZ i j,fun i => ?_⟩
    obtain ⟨k,hk⟩ := hc i
    rw [Pi.sub_apply,mulVec_diagonal] at hk
    exact ⟨k,sub_eq_iff_eq_add.mp hk⟩
  · rintro ⟨d,hd,he,hZ,hc⟩
    apply (extremal_scale d hd he).mpr
    apply far_standard
    · intro i j;rw [Matrix.diagonal_mul];exact hZ i j
    · intro i
      obtain ⟨k,hk⟩ := hc i
      exact ⟨k,by rw [Pi.sub_apply,mulVec_diagonal];exact sub_eq_iff_eq_add.mpr hk⟩
end
end Inhomogeneous
