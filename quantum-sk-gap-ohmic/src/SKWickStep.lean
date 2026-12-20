module
public import SKMixed

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
def strike (e : Pair n) (ps : List (Pair n)) (J : Bonds n) :=
  ∑ i : Fin ps.length, if ps[i] = e then monom J (ps.eraseIdx i) else 0

theorem strike_cons (e a : Pair n) (ps : List (Pair n)) (J : Bonds n) :
    strike e (a::ps) J = (if a = e then monom J ps else 0) + J a * strike e ps J := by
  unfold strike
  refine (Fin.sum_univ_succ (n := ps.length) (fun i => if (a::ps)[i] = e then
    monom J ((a::ps).eraseIdx i) else 0)).trans ?_
  rw [mul_sum]
  simp only [List.eraseIdx_zero,Fin.val_zero,List.tail_cons,
    Fin.val_succ,List.eraseIdx_cons_succ,monom,mul_ite,mul_zero]
  rfl

theorem hit_deriv (e : Pair n) (ps : List (Pair n)) (J : Bonds n) :
    HasDerivAt (fun t => monom (shiftJ J e t) ps) (strike e ps J) 0 := by
  induction ps with
  | nil =>
    simp only [monom,strike,List.length_nil,Finset.univ_eq_empty,Finset.sum_empty]
    exact hasDerivAt_const _ _
  | cons a ps ih =>
    have q : HasDerivAt (fun t => (shiftJ J e t a : ℂ)) (if a = e then 1 else 0) 0 := by
      by_cases ha : a = e
      · simpa only [shiftJ,if_pos ha,Complex.ofReal_one] using!
          ((hasDerivAt_id' (0:ℝ)).const_add (J a)).ofReal_comp
      · simp only [shiftJ,if_neg ha];exact hasDerivAt_const _ _
    rw [strike_cons]
    simp only [monom]
    simpa only [shift_zero,ite_mul,one_mul,zero_mul] using! q.mul ih

def corr (Γ β : ℝ) (A : Mat (Cube n)) (ps es : List (Pair n)) :=
  ∫ J, monom J ps * mixed es (skTrace Γ β A) J ∂bondLaw n

def hit (Γ β : ℝ) (A : Mat (Cube n)) (e : Pair n) (ps es : List (Pair n))
    (i : Fin ps.length) (J : Bonds n) : ℂ :=
  if ps[i] = e then monom J (ps.eraseIdx i) * mixed es (skTrace Γ β A) J else 0

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) {A : Mat (Cube n)} (ha : stringUnit A)
include hg hb ha

theorem product_deriv (e : Pair n) (ps es : List (Pair n)) (J : Bonds n) :
    HasDerivAt (fun t => monom (shiftJ J e t) ps * mixed es (skTrace Γ β A) (shiftJ J e t))
      ((∑ i, hit Γ β A e ps es i J) + monom J ps * mixed (es ++ [e]) (skTrace Γ β A) J) 0 := by
  simpa only [shift_zero,mixed_snoc,strike,hit,sum_mul,ite_mul,zero_mul] using!
    (hit_deriv e ps J).mul ((microscopic_slots hg hb ha es J).2 e)

theorem wick_step (e : Pair n) (ps es : List (Pair n)) :
    corr Γ β A (e::ps) es =
      (∑ i : Fin ps.length, if ps[i] = e then corr Γ β A (ps.eraseIdx i) es else 0) +
      corr Γ β A ps (es ++ [e]) := by
  have hi (i : Fin ps.length) : Integrable (hit Γ β A e ps es i) (bondLaw n) := by
    unfold hit
    by_cases h : ps[i] = e
    · simp only [if_pos h];exact product_int hg hb ha _ _
    · simp only [if_neg h];exact integrable_zero _ _ _
  have hs := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have ht := product_int hg hb ha ps (es++[e])
  have hp := product_int hg hb ha (e::ps) es
  simp only [monom,mul_assoc] at hp
  have q := bond_parts e (f := fun J => monom J ps * mixed es (skTrace Γ β A) J)
    (g := fun J => (∑ i, hit Γ β A e ps es i J) + monom J ps * mixed (es++[e]) (skTrace Γ β A) J)
    (product_deriv hg hb ha e ps es) (product_int hg hb ha _ _) (hs.add ht) hp
  rw [integral_add hs ht,integral_finsetSum _ (fun i _ => hi i)] at q
  unfold corr
  simp only [monom,mul_assoc]
  rw [q]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : ps[i] = e
  · simp only [hit,if_pos h]
  · simp only [hit,if_neg h,integral_zero]

-- REPORTS
end SK
end
end
#check SK.strike_cons
#print axioms SK.strike_cons
#check SK.hit_deriv
#print axioms SK.hit_deriv
#check SK.product_deriv
#print axioms SK.product_deriv
#check SK.wick_step
#print axioms SK.wick_step
