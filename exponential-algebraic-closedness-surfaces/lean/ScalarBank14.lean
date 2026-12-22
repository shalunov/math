module
public import ArctanPolynomial14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

/-- Families of arithmetic expressions in t and atan(t), with completely
arbitrary functions of auxiliary parameters as coefficients. Parameters need
not even range over the reals or be definable. -/
inductive ScalarCode (S : Type)
 | par : (S→ℝ)→ScalarCode S | input | angle
 | add : ScalarCode S→ScalarCode S→ScalarCode S
 | sub : ScalarCode S→ScalarCode S→ScalarCode S
 | mul : ScalarCode S→ScalarCode S→ScalarCode S
namespace ScalarCode
variable {S : Type}

def run : ScalarCode S→S→ℝ→ℝ
  | .par a,x,_ => a x | .input,_,t => t | .angle,_,t => Real.arctan t
  | .add f g,x,t => f.run x t+g.run x t
  | .sub f g,x,t => f.run x t-g.run x t
  | .mul f g,x,t => f.run x t*g.run x t

def poly : ScalarCode S→(Polynomial (Polynomial (S→ℝ)))
  | .par a => C (C a) | .input => C X | .angle => X
  | .add f g => f.poly+g.poly | .sub f g => f.poly-g.poly | .mul f g => f.poly*g.poly

def coeffMap (x : S) : (S→ℝ)→+*ℝ := Pi.evalRingHom _ x
def read (x : S) (t : ℝ) : Polynomial (Polynomial (S→ℝ))→+*ℝ :=
  eval₂RingHom (eval₂RingHom (coeffMap x) t) (Real.arctan t)

set_option backward.isDefEq.respectTransparency false in
theorem correct (f : ScalarCode S) (x : S) (t : ℝ) : read x t f.poly = f.run x t := by
  induction f with
  | par => simp [read,poly,run,coeffMap]
  | input => simp [read,poly,run]
  | angle => simp [read,poly,run]
  | add _ _ h k => simpa [poly,run] using congrArg₂ HAdd.hAdd h k
  | sub f g h k =>
    calc
      read x t (f.sub g).poly = read x t f.poly - read x t g.poly := (read x t).map_sub f.poly g.poly
      _ = (f.sub g).run x t := by rw [h,k];rfl
  | mul _ _ h k => simpa [poly,run] using congrArg₂ HMul.hMul h k

def material (f : ScalarCode S) (x : S) (i : Fin (f.poly.natDegree+1)) : ℝ[X] :=
  (f.poly.coeff i).map (coeffMap x)

theorem realize (f : ScalarCode S) (x : S) : f.run x = apoly (f.material x) := by
  funext t;rw [←correct]
  unfold read
  simp only [coe_eval₂RingHom]
  rw [eval₂_eq_sum_range',←Fin.sum_univ_eq_sum_range]
  · unfold apoly
    apply Finset.sum_congr rfl;intro i _
    simp [material,←eval₂_eq_eval_map]
  exact Nat.lt_succ_self _

theorem uniform (f : ScalarCode S) : ∃ K,∀x,(∃t,f.run x t≠0) → Size (fun t => f.run x t=0) K := by
  let a := fun i : Fin (f.poly.natDegree+1) => (f.poly.coeff i).natDegree
  obtain ⟨d,hd⟩ := Finite.bddAbove_range a
  refine ⟨arctanBound (f.poly.natDegree+1) d,fun x h => ?_⟩
  rw [realize] at h ⊢
  exact apoly_uniform _ d _ (fun i => natDegree_map_le.trans (hd (mem_range_self i))) h

theorem analytic (f : ScalarCode S) (x : S) : AnalyticOnNhd ℝ (f.run x) univ := by
  rw [realize];apply apoly_analytic

def den : ScalarCode S := .add (.par (fun _ => 1)) (.mul .input .input)
def delta : ScalarCode S→ScalarCode S
  | .par _ => .par (fun _ => 0) | .input => den | .angle => .par (fun _ => 1)
  | .add f g => .add f.delta g.delta | .sub f g => .sub f.delta g.delta
  | .mul f g => .add (.mul f.delta g) (.mul f g.delta)

theorem deriv (f : ScalarCode S) (x : S) (t : ℝ) :
    HasDerivAt (f.run x) (f.delta.run x t/(1+t^2)) t := by
  have nonzero : 1+t^2≠0 := by positivity
  induction f with
  | par a => simpa [run,delta] using hasDerivAt_const t (a x)
  | input => convert! hasDerivAt_id t using 1;simp [run,delta,den,←sq,nonzero]
  | angle => exact Real.hasDerivAt_arctan t
  | add f g h k => convert! h.add k using 1;simp [run,delta,add_div]
  | sub f g h k => convert! h.sub k using 1;simp [run,delta,sub_div]
  | mul f g h k => convert! h.mul k using 1;simp only [run,delta];ring
end ScalarCode
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
