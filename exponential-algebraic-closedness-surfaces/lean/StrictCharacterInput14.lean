module
public import StrictSpanningCone14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Cardinal
namespace EAC.ResultI.StrictCone
variable {n d : ℕ} {W : Set (Point n)}

/-- Character projections need not be coordinate projections or primitive. -/
theorem prescribed_log_characters (hc : ClosedG W) (hir : Irred W)
    (B : Rows d n) (dom : Dominant W (fun p => monMap B p.2)) (v : Fin d → ℝ) :
    ∃ c : Fin d → ℝ, ∃ p : ℕ → Point n, (∀ m, p m ∈ W) ∧
      ∀ m j, Real.log ‖monMap B (p m).2 j‖ = c j + (m:ℝ)*v j := by
  classical
  apply with_generic hir
  intro K _ _ _ q hq
  have ind : AlgebraicIndependent ℂ (fun j => values q (character (B j))) :=
    indep_of_dominant dom fun _ hf => q_project hc hq B
      (hf.comp (fun (x : Coord d → ℂ) j => x (.inr j)) (fun _ => Poly.x _))
  let r (m : ℕ) (j : Fin d) := (Real.exp ((m:ℝ)*v j) : ℂ)
  have hn (m j) : r m j ≠ 0 := by simp [r]
  obtain ⟨z,hz⟩ := signal_scaling hc hq (fun j => character (B j)) ind r hn
  choose p hp hcalc using hz
  refine ⟨fun j => Real.log ‖z j‖,p,hp,fun m j => ?_⟩
  have h0 : monMap B (p m).2 j = z j * r m j := hcalc m j
  have hz' : z j ≠ 0 := left_ne_zero_of_mul (h0 ▸ mon_torus B (hc.1 _ (hp _)) j)
  rw [h0,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hz') (norm_ne_zero_iff.mpr (hn m j))]
  rw [show ‖r m j‖ = Real.exp ((m:ℝ)*v j) by exact (Complex.norm_of_nonneg (Real.exp_pos _).le),Real.log_exp]

/-- Genuine multivariate Laurent elimination at the toric dimension upper
bound; polynomial coefficients are constant and retained on all of W. -/
theorem character_graph_eliminant (hc : ClosedG W) (hir : Irred W) (hi : ¬AtLeast W Prod.snd (d+1))
    (B : Rows d n) (j : Fin n) : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ p ∈ W, eval (Fin.cons (p.2 j) (monMap B p.2)) P = 0 := by
  classical
  apply with_generic hir
  intro K _ _ _ q hq
  let F (p : Point n) : Vec (d+1) := Fin.cons (p.2 j) (monMap B p.2)
  have sub : ran q F ⊆ (geom K).closure (ran q Prod.snd) := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact (geom K).subset_closure _ (by simp [geom]) ⟨j,rfl⟩
    | succ i => exact character_closure hc hir.1 hq (B i)
  have rk := ((geom K).cRk_mono sub).trans (((geom K).cRk_closure _).le.trans (rank_bound hq hi))
  have no : ¬ Dominant W F := by
    intro dd
    have fd : AtLeast W F (d+1) := ⟨Function.Embedding.refl _,dd⟩
    have reg (i : Fin (d+1)) : RegularFn (fun p => F p i) := by
      cases i using Fin.cases with
      | zero => exact signal_regular (raw (.inr j))
      | succ i => exact signal_regular (character (B i))
    have h := (rank_low hc hq reg fd).trans rk
    exact (show ¬ (d+1 ≤ d) by omega) (by exact_mod_cast h)
  unfold Dominant at no
  push Not at no
  obtain ⟨f,hf,hzero,y,hy⟩ := no
  obtain ⟨P,hP⟩ := as_polynomial hf
  exact ⟨P,fun eq => hy (by rw [hP,eq,map_zero]),fun p hp => (hP _).symm.trans (hzero p hp)⟩

end EAC.ResultI.StrictCone
end
