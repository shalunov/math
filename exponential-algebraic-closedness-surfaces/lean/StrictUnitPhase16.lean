module
public import StrictTransverseLevel16
public import WeightedPrescribedRoot15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {d:ℕ}
def cayley (x:ℝ):ℂ:=((x:ℂ)+Complex.I)/((x:ℂ)-Complex.I)
theorem cayley_den(x:ℝ):(x:ℂ)-Complex.I≠0:=by
  intro e;have h:=congrArg Complex.im e;simp at h
theorem cayley_norm (x:ℝ):‖cayley x‖=1:=by
  rw [cayley,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr (cayley_den _))]
  have e: starRingEnd ℂ ((x:ℂ)+Complex.I)=(x:ℂ)-Complex.I:=by simp [sub_eq_add_neg]
  rw [←e,Complex.norm_conj]
theorem cayley_inj:Function.Injective cayley:=by
  intro x y e;change (_:ℂ)/_=_/_ at e
  have sum:((x:ℂ)+Complex.I)*((y:ℂ)-Complex.I)=((y:ℂ)+Complex.I)*((x:ℂ)-Complex.I):=(div_eq_div_iff (cayley_den _) (cayley_den _)).mp e
  have im:=congrArg Complex.im sum;simp [Complex.mul_im] at im;linarith
theorem phase_norm_points (r:Fin d→ℝ) (D:BP d) (nz:D≠0):
    ∃u:Vec d,MvPolynomial.eval u D≠0∧∀i,Real.log ‖u i‖=r i:=by
  classical
  let S(i:Fin d):Set ℂ:=range (fun x:ℝ=>(Real.exp (r i):ℂ)*cayley x)
  have infi(i): (S i).Infinite:=infinite_range_of_injective (fun a b eq=>cayley_inj (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) eq))
  by_contra! fail
  apply nz;apply MvPolynomial.funext_set S infi
  intro u hu;rw [map_zero];by_contra e
  obtain ⟨i,bad⟩:=fail u e;apply bad
  obtain ⟨x,eq⟩:=hu i (mem_univ _)
  rw [←eq,norm_mul,cayley_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp]
end EAC.ResultI.Phase15
end
