module
public import StrictGaugeFlux15
public import StrictResidueRankDrop15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n k : ℕ}

/-- New frame after crossing an honest divisor with order vector ν. It
simultaneously removes the new trivialization character, keeps all old
trivializations invisible, and commutes with *every* minor at *every* point. -/
theorem residue_frame (P : Matrix (Fin (d+1)) (Fin n) ℂ) (ν : Vec n) (nz : P *ᵥ ν ≠ 0) :
    ∃ (Q : Matrix (Fin d) (Fin n) ℂ) (c : ℂ), c ≠ 0 ∧
      Q *ᵥ ν = 0 ∧ (∀ {m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ), P * A = 0 → Q * A = 0) ∧
      ∀ J : Matrix (Fin n) (Fin (d+1)) ℂ, (∀ i, J i 0 = ν i) →
        c * (P * J).det = (Q * J.submatrix id Fin.succ).det := by
  classical
  let e : Vec (d+1) := Pi.single 0 1
  have en : e ≠ 0 := by intro h; simpa [e] using congrFun h 0
  obtain ⟨g,hg⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R:=ℂ) nz en
  let T := g.toLinearEquiv.toLinearMap.toMatrix'
  let N := T * P
  let Q := N.submatrix Fin.succ id
  have Nν : N *ᵥ ν = e := by simpa [N,T,← Matrix.mulVec_mulVec] using hg
  refine ⟨Q,T.det,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨v,nv,hv⟩ := T.exists_mulVec_eq_zero_iff.mpr h
    exact nv (g.injective (by simpa [T] using hv))
  · ext b
    exact (show (N *ᵥ ν) b.succ = 0 from (congrFun Nν b.succ).trans (by simp [e]))
  · intro m A hz
    have hN : N * A = 0 := by simp [N,Matrix.mul_assoc,hz]
    ext b a; exact congrFun (congrFun hN b.succ) a
  · intro J J0
    have col (j : Fin (d+1)) : (N * J) j 0 = e j := by
      change (∑ i, N j i * J i 0) = e j
      simp_rw [J0]
      exact congrFun Nν j
    have eq : (N*J).det = ((N*J).submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
      · simp [col,e]
      · intro i _ ni; simp [col,e,ni]
      · simp
    have sub : (N*J).submatrix Fin.succ Fin.succ = Q * J.submatrix id Fin.succ := by
      ext a b; rfl
    exact (show T.det * (P*J).det = (N*J).det by change _ = ((T*P)*J).det; rw [Matrix.mul_assoc,Matrix.det_mul]).trans
      (eq.trans (congrArg Matrix.det sub))

/-- The gauge matrix for coordinate functions on a boundary stratum grows
by the actual normal order column (the transition of the normal line). -/
def appendOrders (ν : Fin n → ℤ) (A : Rows n k) : Rows n (k+1) :=
  fun i => Fin.cons (ν i) (A i)

theorem annihilates_append (Q : Matrix (Fin d) (Fin n) ℂ) (ν : Fin n → ℤ) (A : Rows n k)
    (h : Q *ᵥ (fun i => (ν i : ℂ)) = 0) (ha : Q * castOrders A = 0) :
    Q * castOrders (appendOrders ν A) = 0 := by
  ext i j; cases j using Fin.cases with
  | zero =>
    change (∑ a, Q i a * ((appendOrders ν A a 0 : ℤ) : ℂ)) = 0
    simpa [appendOrders,Matrix.mulVec,dotProduct] using congrFun h i
  | succ j =>
    change (∑ a, Q i a * ((appendOrders ν A a j.succ : ℤ) : ℂ)) = 0
    simpa [appendOrders,Matrix.mul_apply,castOrders] using congrFun (congrFun ha i) j

/-- Same degree-drop and same gauge at every chart having the selected
normal order vector. This permits iteration on nontrivial normal bundles. -/
theorem simultaneous_divisor_descent (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (ν : Fin n → ℤ) (A : Rows n k) (ha : P * castOrders A = 0)
    (nz : P *ᵥ (fun i => (ν i : ℂ)) ≠ 0) :
    ∃ (Q : Matrix (Fin d) (Fin n) ℂ) (c : ℂ), c ≠ 0 ∧ Q * castOrders (appendOrders ν A) = 0 ∧
      ∀ (C : Rows n (d+1)), (∀ i, C i 0 = ν i) → ∀ (u : Fin n → Vec (d+1) → ℂ) (y : Vec d),
      (∀ i, DifferentiableAt ℂ (u i) (boundaryInclusion d y)) →
      c * normedVolume P C u (boundaryInclusion d y) =
        normedVolume Q (remainingOrders C) (fun i => u i ∘ boundaryInclusion d) y := by
  obtain ⟨Q,c,cn,qn,qk,jac⟩ := residue_frame P _ nz
  refine ⟨Q,c,cn,annihilates_append Q ν A qn (qk _ ha),?_⟩
  intro C hc u y du
  have J := jac (cornerJac C u (boundaryInclusion d y)) (fun i =>
    (boundaryJac_normal C u y i).trans (congrArg ((↑) : ℤ → ℂ) (hc i)))
  have ej : (cornerJac C u (boundaryInclusion d y)).submatrix id Fin.succ =
    cornerJac (remainingOrders C) (fun i => u i ∘ boundaryInclusion d) y := by
    ext a b; exact boundaryJac_tangent C u y du a b
  simpa [normedVolume,ej] using J

end EAC.ResultI.StrictCone
end
