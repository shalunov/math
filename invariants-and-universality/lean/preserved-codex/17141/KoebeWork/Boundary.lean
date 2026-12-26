import KoebeWork.Develop

/-! The prescribed π/3 outer angles force equal positive radii on all
three marked vertices. -/
namespace PlanarHost.PackingData
open Real SimpleGraph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V} {P : PackingData G a b c}
variable {r : V → ℝ} {s : G.Dart → Angle}

private theorem eq_lengths {x y z : ℝ} (u : ℂ) (hu : ‖u‖ = 1)
    (w : ℂ) (hw : w = Complex.exp (((π - -(π / 3) : ℝ) : ℂ) * Complex.I))
    (h : (x : ℂ) * u + (y : ℂ) * (u*w) + (z : ℂ) * (u*w*w) = 0) : y = z := by
  have hn : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have he : (x : ℂ) + (y : ℂ) * w + (z : ℂ) * (w*w) = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination h
  have hi := congrArg Complex.im he
  simp only [hw,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,zero_add,Complex.zero_im,Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_neg,Real.cos_neg,
    Real.cos_pi_div_three,Real.sin_pi_div_three] at hi
  apply mul_left_cancel₀ (show Real.sqrt 3 ≠ 0 by positivity)
  linear_combination -2 * hi

theorem Frame.outer_edge_eq [Fintype V] (hs : P.Frame r s) (hr : ∀ i, 0 < r i)
    (d : G.Dart) (hd : P.face d = P.face P.outside) : r d.fst = r d.snd := by
  have h := P.close_missing _ hs.skew (hs.close_inside hr) d
  let w := Complex.exp (((π - -(π / 3) : ℝ) : ℂ) * Complex.I)
  have step (e : G.Dart) (he : P.face e = P.face P.outside) :
      unit (s (P.rot e)) = unit (s e) * w := by
    rw [hs.walk,unit_add,beta,P.face_rot,ite_eq_left he]
  rw [vec,vec,vec,step (P.rot d) ((P.face_rot d).trans hd),step d hd,
    P.rot_fst, P.rot_fst, P.rot_two_snd] at h
  have he := eq_lengths _ (unit_norm _) w rfl h
  linarith only [he]

theorem Frame.outer_equal [Fintype V] (hs : P.Frame r s) (hr : ∀ i, 0 < r i) :
    r a = r b ∧ r b = r c := by
  refine ⟨hs.outer_edge_eq hr P.outside rfl, ?_⟩
  simpa using hs.outer_edge_eq hr (P.rot P.outside) (P.face_rot P.outside)

end
end PlanarHost.PackingData
