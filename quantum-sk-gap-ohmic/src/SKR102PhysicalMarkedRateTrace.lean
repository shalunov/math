module

public import SKSlabDomain

@[expose] public section


noncomputable section
open scoped InnerProductSpace lp Classical
namespace SK.Slab18

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Changing the bounded transverse insertion changes the full positive heat
trace by the sharp exponential op-norm cost. The two energy frames are
those of perturbations of one and the same original diagonal Hamiltonian. -/
theorem relative_heat_trace
    (d a b : HilbertBasis I ℝ E) (D A B : I → ℝ) (P Q : E →L[ℝ] E)
    (p : P.IsSymmetric)
    (hA : ∀ i, equation d D P (a i) (A i))
    (hB : ∀ i, equation d D Q (b i) (B i))
    {C t : ℝ} (lo : ∀ i,-C ≤ A i) (ht : 0<t)
    (ha : Summable (fun i=>Real.exp (-t*A i)))
    (hb : Summable (fun i=>Real.exp (-t*B i))) :
    (∑' i, Real.exp (-t*B i)) ≤ Real.exp (t*‖Q-P‖)*(∑' i,Real.exp (-t*A i)) := by
  have hEq (i : I) : equation a A (Q-P) (b i) (B i) := by
    have hs := mode_graph d b D B Q hB i
    have H : graph a A (b i) (B i • b i + (Q-P) (b i)) := by
      apply (perturb_graph d a D A P p hA _ _).mpr
      have e : B i • b i + (Q-P) (b i) + P (b i) = B i • b i + Q (b i) := by
        simp only [sub_apply]
        abel
      rw [e]
      exact hs
    intro j
    have h := H j
    simp only [map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [sub_mul]
    linarith only [h]
  let f (i j : I) := Real.exp (-t*A j)*(a.repr (b i) j)^2
  have col (j : I) : HasSum (fun i=>f i j) (Real.exp (-t*A j)) := by
    have h := sqsum b (a j)
    rw [a.orthonormal.norm_eq_one,one_pow] at h
    simpa only [f,HilbertBasis.repr_apply_apply,real_inner_comm (a j),mul_one] using
      h.mul_left (Real.exp (-t*A j))
  have hp : Summable (fun z : I×I=>f z.2 z.1) := by
    rw [summable_prod_of_nonneg (fun z => by unfold f; positivity)]
    exact ⟨fun j=>(col j).summable,ha.congr fun j=>(col j).tsum_eq.symm⟩
  have hq : Summable (fun z : I×I=>f z.1 z.2) :=
    (Equiv.prodComm I I).summable_iff.mpr hp
  have h0 (z : I×I) : 0≤f z.1 z.2 := by unfold f; positivity
  have hg := (summable_prod_of_nonneg h0).mp hq
  have hswap : (∑' z : I×I,f z.1 z.2) = ∑' z : I×I,f z.2 z.1 :=
    (Equiv.prodComm I I).tsum_eq (fun z : I×I=>f z.2 z.1)
  calc
    _ ≤ ∑' i,Real.exp (t*‖Q-P‖)*(∑' j,f i j) :=
      hb.tsum_le_tsum
        (fun i=>exp_bound a A (Q-P) lo (hEq i) (b.orthonormal.norm_eq_one i) ht)
        (hg.2.mul_left _)
    _ = _ := by
      rw [tsum_mul_left,←hq.tsum_prod,hswap,hp.tsum_prod]
      congr 1
      exact tsum_congr fun j=>(col j).tsum_eq

end SK.Slab18
#print axioms SK.Slab18.relative_heat_trace
