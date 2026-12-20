module
public import SKPencil

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open Matrix
variable {m : ℕ}

def momentBlock (m : ℕ) (v : ℕ → ℝ) (s : ℕ) : Block (m+1) :=
  Matrix.of fun i j => v (i.val+j.val+s)

theorem shifted_rows {v : ℕ → ℝ} {V : Block (m+1)} {d : Fin (m+1) → ℝ} (u : IsUnit V)
    (a : momentBlock m v 0 = V * star V) (b : momentBlock m v 1 = V * diagonal d * star V)
    (i j : Fin (m+1)) (e : j.val = i.val+1) : V j = (V * diagonal d) i := by
  apply Matrix.vecMul_injective_of_isUnit u.star
  funext k
  change (V * star V) j k = (V * diagonal d * star V) i k
  rw [← a,← b]
  change v (j.val+k.val+0) = v (i.val+k.val+1)
  congr 1;omega

theorem geometric_rows {v : ℕ → ℝ} {V : Block (m+1)} {d : Fin (m+1) → ℝ} (u : IsUnit V)
    (a : momentBlock m v 0 = V * star V) (b : momentBlock m v 1 = V * diagonal d * star V)
    (i k : Fin (m+1)) : V i k = V 0 k * d k ^ i.val := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [shifted_rows u a b i.castSucc i.succ rfl,mul_diagonal,ih,Fin.val_succ,
      Fin.val_castSucc,pow_succ,mul_assoc]

theorem strict_quadrature {v : ℕ → ℝ} (a : (momentBlock m v 0).PosDef)
    (b : (momentBlock m v 1).PosDef) :
    ∃ w d : Fin (m+1) → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, 0 < d k) ∧
      ∀ j ≤ 2*m+1, v j = ∑ k, w k * d k ^ j := by
  obtain ⟨V,d,u,p,l,r⟩ := strict_pencil a b
  refine ⟨fun k => (V 0 k)^2,d,fun k => sq_nonneg _,p,fun j hj => ?_⟩
  have h : ∃ (i q : Fin (m+1)) (s : ℕ), (s = 0 ∨ s = 1) ∧ j = i.val+q.val+s := by
    refine ⟨⟨min j m,by omega⟩,⟨min (j-m) m,by omega⟩,j-2*m,by omega,?_⟩
    simp only;omega
  obtain ⟨i,q,s,hs,rfl⟩ := h
  have f := geometric_rows u l r
  change momentBlock m v s i q = _
  rcases hs with rfl|rfl
  · rw [l,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,star_trivial,f i,f q,
      Nat.add_zero (i.val+q.val),pow_add (d k) i.val q.val];ring
  rw [r,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,star_trivial,f i,f q,
    pow_succ (d k) (i.val+q.val),pow_add (d k) i.val q.val];ring

-- REPORTS
end SK
end
end
#check SK.shifted_rows
#print axioms SK.shifted_rows
#check SK.geometric_rows
#print axioms SK.geometric_rows
#check SK.strict_quadrature
#print axioms SK.strict_quadrature
