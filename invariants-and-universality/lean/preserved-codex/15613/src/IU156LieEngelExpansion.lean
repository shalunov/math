module
public import IU156LieEngel
public import IU156Tests

/-! Theorem 15.6.1, printed p. 302. Expand each word up to degree three
and collect the terms belonging to the same set of variables. -/
@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.LieEngel
noncomputable section
open AdditiveWord

variable {K G : Type u} [Field K] [LieRing G] [LieAlgebra K G]

/-- Ordered coefficients before collecting permutations. The negative
term uses [x,[y,z]] = -[[x,y],z]. -/
def cubic : AdditiveWord K → ℕ → ℕ → ℕ → K
  | .zero, _, _, _ | .var _, _, _, _ => 0
  | .neg p, i, j, k => -cubic p i j k
  | .add p q, i, j, k => cubic p i j k + cubic q i j k
  | .mul p q, i, j, k => p.quad i j * q.linear k - p.linear i * q.quad j k
  | .smul a p, i, j, k => a * cubic p i j k

def expand3 (p : AdditiveWord K) (s : Finset ℕ) (v : ℕ → G) : G :=
  (∑ i ∈ s, p.linear i • v i) +
  (∑ i ∈ s, ∑ j ∈ s, p.quad i j • ⁅v i, v j⁆) +
   ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, cubic p i j k • ⁅⁅v i, v j⁆, v k⁆

theorem eval_cut3 (h : Engel G) (p : AdditiveWord K) (s : Finset ℕ) (v : ℕ → G) :
    p.eval (fun x y => ⁅x, y⁆) (fun k x => k • x) (fun i => if i ∈ s then v i else 0) =
      expand3 p s v := by
  induction p with
  | zero => simp [eval, expand3, linear, quad, cubic]
  | var i => simp [eval, expand3, linear, quad, cubic, ite_smul]
  | neg p ih =>
    rw [eval, ih]
    simp only [expand3, linear, quad, cubic, neg_smul, Finset.sum_neg_distrib]
    abel
  | add p q ih jh =>
    rw [eval, ih, jh]
    simp only [expand3, linear, quad, cubic, add_smul, Finset.sum_add_distrib]
    abel
  | smul k p ih =>
    rw [eval, ih]
    simp only [expand3, linear, quad, cubic, smul_add, Finset.smul_sum, mul_smul]
  | mul p q ih jh =>
    rw [eval, ih, jh]
    simp only [expand3, linear, quad, cubic, add_lie, sum_lie, smul_lie, class_three h,
      smul_zero, Finset.sum_const_zero, zero_smul, add_zero, zero_add]
    simp only [lie_add, lie_sum, lie_smul, right_triple h, pair_pair h, adj_product h,
      smul_zero, Finset.sum_const_zero, add_zero, smul_add, Finset.smul_sum,
      mul_smul, sub_smul, smul_neg, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel

def one (p : AdditiveWord K) (v : ℕ → G) (i : ℕ) := p.linear i • v i

def pair (p : AdditiveWord K) (v : ℕ → G) (i j : ℕ) :=
  p.quad i j • ⁅v i, v j⁆ + p.quad j i • ⁅v j, v i⁆

def block (p : AdditiveWord K) (v : ℕ → G) (i j k : ℕ) :=
  cubic p i j k • ⁅⁅v i, v j⁆, v k⁆ +
  cubic p j i k • ⁅⁅v j, v i⁆, v k⁆ +
  cubic p j k i • ⁅⁅v j, v k⁆, v i⁆

def triple (p : AdditiveWord K) (v : ℕ → G) (i j k : ℕ) :=
  block p v i j k + block p v i k j

def delta (p : AdditiveWord K) (v : ℕ → G) (i : ℕ) (s : Finset ℕ) :=
  one p v i + (∑ j ∈ s, pair p v i j) + ∑ j ∈ s, ∑ k ∈ s, block p v i j k

theorem expand3_insert (h : Engel G) (p : AdditiveWord K) (v : ℕ → G)
    {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    expand3 p (insert i s) v = expand3 p s v + delta p v i s := by
  simp only [expand3, delta, block, one, pair, Finset.sum_insert hi, Finset.sum_add_distrib,
    lie_self, zero_lie, show ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 0 from h, third_repeat h, smul_zero, Finset.sum_const_zero]
  abel

theorem delta_insert (h : Engel G) (p : AdditiveWord K) (v : ℕ → G)
    (i : ℕ) {s : Finset ℕ} {j : ℕ} (hj : j ∉ s) :
    delta p v i (insert j s) = delta p v i s + pair p v i j +
      ∑ k ∈ s, triple p v i j k := by
  have hh : block p v i j j = 0 := by simp only [block, h (v i) (v j), third_repeat h, lie_self, zero_lie, smul_zero, add_zero]
  simp only [delta, triple, Finset.sum_insert hj, hh, Finset.sum_add_distrib]
  abel

def pairCoeff (p : AdditiveWord K) (i j : ℕ) := p.quad i j - p.quad j i

def tripleCoeff (p : AdditiveWord K) (i j k : ℕ) :=
  (cubic p i j k - cubic p j i k + cubic p j k i) -
    (cubic p i k j - cubic p k i j + cubic p k j i)

theorem pair_eq (p : AdditiveWord K) (v : ℕ → G) (i j : ℕ) :
    pair p v i j = pairCoeff p i j • ⁅v i, v j⁆ := by
  rw [pair, pairCoeff, ← lie_skew (v j) (v i), smul_neg, sub_smul, sub_eq_add_neg]

theorem block_eq (h : Engel G) (p : AdditiveWord K) (v : ℕ → G) (i j k : ℕ) :
    block p v i j k =
      (cubic p i j k - cubic p j i k + cubic p j k i) • ⁅⁅v i, v j⁆, v k⁆ := by
  rw [block, flip12 (v j) (v i), ← cycle h (v i) (v j) (v k), smul_neg,
    add_smul, sub_smul, sub_eq_add_neg]

theorem triple_eq (h : Engel G) (p : AdditiveWord K) (v : ℕ → G) (i j k : ℕ) :
    triple p v i j k = tripleCoeff p i j k • ⁅⁅v i, v j⁆, v k⁆ := by
  rw [triple, tripleCoeff, block_eq h, block_eq h, flip23 h (v i) (v k) (v j),
    smul_neg, sub_smul, ← sub_eq_add_neg]

#print axioms eval_cut3
#print axioms expand3_insert
#print axioms delta_insert
#print axioms triple_eq
end
end IU.Root.Ch17.JointGroups.Boundary.LieEngel
