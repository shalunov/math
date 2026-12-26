import KoebeWork.Phase
import KoebeWork.SepWinding

/-! Straight-line development from balanced radii. The internal triangles
close by the cosine and sine laws. The outer face closes by cancellation,
so integration of the displacement on the *whole* sphere is legitimate. -/
namespace PlanarHost.PackingData
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V} {P : PackingData G a b c}
variable {r : V → ℝ} {s : G.Dart → Angle}

def vec (r : V → ℝ) (s : G.Dart → Angle) (d : G.Dart) :=
  ((r d.fst + r d.snd : ℝ) : ℂ) * unit (s d)

theorem Frame.skew (h : P.Frame r s) (d : G.Dart) : vec r s d.symm = - vec r s d := by
  change ((r d.snd+r d.fst : ℝ) : ℂ) * unit (s d.symm) = _
  rw [add_comm,h.reverse,unit_add,Complex.exp_pi_mul_I,mul_neg_one,mul_neg]
  rfl

theorem Frame.close_inside (h : P.Frame r s) (hr : ∀ i, 0 < r i) (d : G.Dart)
    (hin : P.face d ≠ P.face P.outside) :
    vec r s d + vec r s (P.rot d) + vec r s (P.rot (P.rot d)) = 0 := by
  have h1 : unit (s (P.rot d)) = unit (s d) *
      cornerTurn (r d.snd) (r (P.rot d).snd) (r d.fst) := by
    rw [h.walk d,unit_add]
    simp only [beta,face_rot,ite_eq_right hin,alpha,rot_fst,rot_two_snd,cornerTurn]
  have h2 : unit (s (P.rot (P.rot d))) = unit (s (P.rot d)) *
      cornerTurn (r (P.rot d).snd) (r d.fst) (r d.snd) := by
    rw [h.walk (P.rot d),unit_add]
    simp only [beta,face_rot,ite_eq_right hin,alpha,rot_fst,rot_three,rot_two_snd,cornerTurn]
  simp only [vec,rot_fst,rot_two_snd,h2,h1]
  linear_combination (unit (s d)) * cornerTurn_closure (hr d.fst) (hr d.snd) (hr (P.rot d).snd)

/-- A single omitted triangle equation follows from all the others. -/
theorem close_missing [Fintype V] (P : PackingData G a b c)
    (v : G.Dart → ℂ) (sk : ∀ d, v d.symm = - v d)
    (inside : ∀ d, P.face d ≠ P.face P.outside →
      v d + v (P.rot d) + v (P.rot (P.rot d)) = 0) :
    ∀ d, v d + v (P.rot d) + v (P.rot (P.rot d)) = 0 := by
  let e : Equiv.Perm G.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  have total : ∑ d, v d = 0 := by
    have he : (∑ d, v d) = - ∑ d, v d := by
      rw [← sum_neg_distrib]
      exact Fintype.sum_equiv e _ _ fun d => by
        change v d = -v d.symm
        rw [sk,neg_neg]
    have hzero : (2 : ℂ) * (∑ d, v d) = 0 := by
      rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
      exact he
    exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  let f (d : G.Dart) := v d + v (P.rot d) + v (P.rot (P.rot d))
  have tot : ∑ d, f d = 0 := by
    unfold f
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp P.rot (fun d => v (P.rot d)),
      Equiv.sum_comp P.rot v,total,zero_add,zero_add]
  have shift (d) : f (P.rot d) = f d := by
    unfold f
    rw [rot_three]
    abel
  intro d
  by_cases h : P.face d = P.face P.outside
  · let S := univ.filter (fun i => P.face i = P.face P.outside)
    have eq : ∑ i, f i = ∑ _i ∈ S, f d := by
      rw [← sum_filter_of_ne (p := fun i => P.face i = P.face P.outside) (f := f)
        (fun i _ hn => by_contra fun he => hn (inside i he))]
      apply sum_congr rfl
      intro i hi
      have h2 := (mem_filter.mp hi).2.trans h.symm
      rcases (P.face_eq_iff i d).mp h2 with rfl|rfl|rfl <;> simp only [shift]
    rw [eq,sum_const,show S.card = 3 from P.face_fibers _,nsmul_eq_mul] at tot
    exact (mul_eq_zero.mp tot).resolve_left (by norm_num)
  · exact inside d h

theorem Frame.develop [Fintype V] (h : P.Frame r s) (hr : ∀ i, 0 < r i) :
    ∃ z : V → ℂ, ∀ d : G.Dart, vec r s d = z d.snd - z d.fst :=
  P.exactPotential _ h.skew (P.close_missing _ h.skew (h.close_inside hr))

variable {z : V → ℂ}

theorem length_sq (hr : ∀ i, 0 < r i)
    (hz : ∀ d : G.Dart, vec r s d = z d.snd - z d.fst) (i j : V) (h : G.Adj i j) :
    ((z j).re - (z i).re)^2 + ((z j).im - (z i).im)^2 = (r i + r j)^2 := by
  have hn : ‖z j - z i‖ = r i + r j := by
    rw [← hz ⟨(i,j),h⟩, vec, Complex.norm_mul, unit_norm, mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_pos (add_pos (hr _) (hr _))
  rw [← hn,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,pow_two]

private theorem cross (u v : ℝ) (w : ℂ) (t : ℝ) (hw : ‖w‖ = 1) :
    (u*w).re * ((v : ℂ) * (w*Complex.exp (t * Complex.I))).im -
    (u*w).im * ((v : ℂ) * (w*Complex.exp (t * Complex.I))).re = u*v*Real.sin t := by
  have hn := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply,hw,one_pow] at hn
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (u*v*Real.sin t) * hn

theorem Frame.orientation (h : P.Frame r s) (hr : ∀ i, 0 < r i)
    (hz : ∀ d : G.Dart, vec r s d = z d.snd - z d.fst) :
    Sep.Oriented P (fun i => (z i).re) (fun i => (z i).im) := by
  intro i j k ht
  let d : G.Dart := ⟨(i,j),P.edge _ _ _ ht⟩
  have hk : (P.rot d).snd = k := P.third_eq d ht
  have h₁ : z j - z i = ((r i + r j : ℝ) : ℂ) * unit (s d) := (hz d).symm
  have h₂ : z k - z i =
      ((r i + r k : ℝ) : ℂ) * (unit (s d) * Complex.exp ((P.beta r d) * Complex.I)) := by
    have he := hz (P.turn d)
    rw [vec,P.turn_fst,P.turn_snd,hk,h.pivot,unit_add] at he
    exact he.symm
  have det : Sep.area (fun i => (z i).re) (fun i => (z i).im) i j k =
      (r i+r j)*(r i+r k)*Real.sin (P.beta r d) := by
    unfold Sep.area
    rw [← Complex.sub_re,← Complex.sub_im,← Complex.sub_im,← Complex.sub_re,h₁,h₂]
    exact cross _ _ _ _ (unit_norm _)
  have ote : P.face d = P.face P.outside ↔ P.Outer i j k := by
    rw [P.onOuter,hk]
  rw [det,beta]
  constructor
  · intro ho
    rw [ite_eq_left (ote.mpr ho),Real.sin_neg,Real.sin_pi_div_three]
    have hpos := mul_pos (add_pos (hr i) (hr j)) (add_pos (hr i) (hr k))
    exact mul_neg_of_pos_of_neg hpos (neg_neg_of_pos (by positivity))
  · intro hi
    rw [ite_eq_right (mt ote.mp hi)]
    exact mul_pos (mul_pos (add_pos (hr i) (hr j)) (add_pos (hr i) (hr k)))
      (Real.sin_pos_of_pos_of_lt_pi (cornerAngle_pos (hr _) (hr _) (hr _))
        (cornerAngle_lt_pi (hr _) (hr _) (hr _)))

end
end PlanarHost.PackingData
