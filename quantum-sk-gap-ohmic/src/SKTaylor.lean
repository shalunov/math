module
public import SKRealMom

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex
def tayCoeff (x : ℝ) (k : ℕ) := (I*x)^k / (k.factorial:ℂ)

def poly (x r s t : ℝ) (f : Moments) (N : ℕ) : Moments := fun a b c =>
  ∑ k ∈ range N, tayCoeff x k * jet r s t f k a b c

theorem poly_succ (x r s t : ℝ) (f : Moments) (N a b c : ℕ) :
    poly x r s t f (N+1) a b c = poly x r s t f N a b c +
      tayCoeff x N * jet r s t f N a b c := sum_range_succ _ _

theorem zero_poly (x r s t : ℝ) (f : Moments) : poly x r s t f 0 = fun _ _ _ => 0 := by
  funext a b c;simp [poly]

theorem poly_zero (x : ℝ) (f : Moments) (N a b c : ℕ) :
    poly x 0 0 0 f (N+1) a b c = f a b c := by
  induction N with
  | zero => simp [poly,tayCoeff,jet]
  | succ k ih => rw [poly_succ,ih];simp [jet]

variable {r s t : ℝ → ℝ} {u R S' T' : ℝ}
  (hr : HasDerivAt r R u) (hs : HasDerivAt s S' u) (ht : HasDerivAt t T' u)
include hr hs ht

set_option maxHeartbeats 1800000 in
theorem jet_deriv (f : Moments) (k a b c : ℕ) :
    HasDerivAt (fun v => jet (r v) (s v) (t v) f (k+1) a b c)
      (((k:ℂ)+1)*(R*jet (r u) (s u) (t u) f k (a+1) b c +
       S'*jet (r u) (s u) (t u) f k a (b+1) c + T'*jet (r u) (s u) (t u) f k a b (c+1))) u := by
  induction k generalizing a b c with
  | zero =>
    simp only [jet,Nat.cast_zero,zero_add,one_mul]
    exact
      (((hr.ofReal_comp.mul_const (f (a+1) b c)).add
        (hs.ofReal_comp.mul_const (f a (b+1) c))).add (ht.ofReal_comp.mul_const (f a b (c+1))))
  | succ k ih =>
    have e := ((hr.ofReal_comp.mul (ih (a+1) b c)).add
      (hs.ofReal_comp.mul (ih a (b+1) c))).add (ht.ofReal_comp.mul (ih a b (c+1)))
    convert e using 1 <;> try rfl
    simp only [jet,Nat.cast_succ]
    ring

set_option maxHeartbeats 1200000 in
theorem poly_deriv (x : ℝ) (f : Moments) (N a b c : ℕ) :
    HasDerivAt (fun v => poly x (r v) (s v) (t v) f (N+1) a b c)
      (I*x*(R*poly x (r u) (s u) (t u) f N (a+1) b c +
       S'*poly x (r u) (s u) (t u) f N a (b+1) c + T'*poly x (r u) (s u) (t u) f N a b (c+1))) u := by
  induction N with
  | zero => simp [poly,jet,hasDerivAt_const]
  | succ k ih =>
    have e := ih.add ((jet_deriv hr hs ht f k a b c).const_mul (tayCoeff x (k+1)))
    convert e using 1 <;> try rfl
    · funext v;exact poly_succ _ _ _ _ _ _ _ _ _
    simp only [poly_succ,tayCoeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have h : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
    ring

-- REPORTS
end SK
end
end
#check SK.poly_succ
#print axioms SK.poly_succ
#check SK.zero_poly
#print axioms SK.zero_poly
#check SK.poly_zero
#print axioms SK.poly_zero
#check SK.jet_deriv
#print axioms SK.jet_deriv
#check SK.poly_deriv
#print axioms SK.poly_deriv
