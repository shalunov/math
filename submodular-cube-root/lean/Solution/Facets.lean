import Solution.Normal

/-! The compiled list of rational halfspaces evaluates to the normalized
    inequalities. Repeated scales give repeated constraints in this list. -/
open Finset
namespace Cube.Fit.Norm
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
  {t : I → ℚ}

namespace Evaluation
variable {U J : Type} [DecidableEq U] [Fintype U]

noncomputable def applyRow (x : U → ℝ) (f : (U → ℚ) → ℚ) :=
  ∑ l, (f (unitVec l) : ℝ) * x l

lemma coord (x : U → ℝ) (k : U) : applyRow x (fun z => z k) = x k := by
  rw [applyRow,sum_eq_single_of_mem k (mem_univ _)]
  · simp [unitVec]
  · intro l _ h
    simp [unitVec,h]

lemma finite (x : U → ℝ) (B : Finset J) (f : J → (U → ℚ) → ℚ) :
    applyRow x (fun z => ∑ j ∈ B, f j z) = ∑ j ∈ B, applyRow x (f j) := by
  unfold applyRow
  push_cast
  simp only [sum_mul]
  rw [sum_comm]

lemma times (x : U → ℝ) (c : ℚ) (f : (U → ℚ) → ℚ) :
    applyRow x (fun z => c * f z) = (c:ℝ) * applyRow x f := by
  simp [applyRow,mul_sum,mul_assoc]

lemma minus (x : U → ℝ) (f g : (U → ℚ) → ℚ) :
    applyRow x (fun z => f z - g z) = applyRow x f - applyRow x g := by
  simp [applyRow,sub_mul,sum_sub_distrib]

lemma negative (x : U → ℝ) (f : (U → ℚ) → ℚ) :
    applyRow x (fun z => -(f z)) = -(applyRow x f) := by
  simp [applyRow,sum_neg_distrib]

lemma y (x : X V t → ℝ) (A : I → Finset V) (j : I) (i : V) :
    applyRow x (fun z => Y A z j i) = Y A x j i := by
  by_cases h : i ∈ A j
  · simp only [Y,ite_eq_left h,coord]
  · simp [Y,h,applyRow]

lemma d (x : X V t → ℝ) (s : S t) (i : V) :
    applyRow x (fun z => D z s i) = D x s i := coord x _

lemma c (x : X V t → ℝ) (v : I → ℚ) (s : S t) (b j : I) :
    applyRow x (fun z => C v z s b j) = C v x s b j := by
  by_cases h : keep V v s.val b j = true
  · simp only [C,ite_eq_left h,coord]
  · simp [C,h,applyRow]

lemma allY (x : X V t → ℝ) (A : I → Finset V) (j : I) (B : Finset V) :
    applyRow x (fun z => ∑ i ∈ B, Y A z j i) = ∑ i ∈ B, Y A x j i := by
  rw [finite x B (fun i z => Y A z j i)]
  exact sum_congr rfl fun i _ => y x A j i

lemma test_bound (x : X V t → ℝ) (A : I → Finset V) (j : I) (i : V) :
    Descent.test (boundF A t j i) x = Y A x j i - D x (atRow t j) i := by
  exact (minus x (fun z => Y A z j i) (fun z => D z (atRow t j) i)).trans
    (congrArg₂ (· - ·) (y x A j i) (d x (atRow t j) i))

lemma test_low (x : X V t → ℝ) (A : I → Finset V) (v : I → ℚ) (j : I) :
    Descent.test (lowF A v t j) x = -(∑ i, Y A x j i) := by
  exact (negative x (fun z => ∑ i, Y A z j i)).trans (congrArg Neg.neg (allY x A j univ))

lemma test_high (x : X V t → ℝ) (A : I → Finset V) (j : I) :
    Descent.test (highF A t j) x = ∑ i, Y A x j i :=
  allY x A j univ

lemma test_rows (x : X V t → ℝ) (A : I → Finset V) (v : I → ℚ) (j b : I) :
    Descent.test (rowF A v t j b) x = ∑ i ∈ A b, Y A x j i :=
  allY x A j (A b)

lemma test_pair (x : X V t → ℝ) (v : I → ℚ) (s : S t) (b j : I) (i : V) :
    Descent.test (pairF v s b j i) x = D x s i - C v x s b j := by
  exact (minus x (fun z => D z s i) (fun z => C v z s b j)).trans
    (congrArg₂ (· - ·) (d x s i) (c x v s b j))

lemma test_budget (x : X V t → ℝ) (v q : I → ℚ) :
    Descent.test (budgetF V v t q) x =
      ∑ s : S t, ∑ b, ∑ j, (s.val:ℝ)^2 * (q b:ℝ) * (q j:ℝ) * C v x s b j := by
  let term := fun (s : S t) (b j : I) (z : X V t → ℚ) =>
    s.val^2 * q b * q j * C v z s b j
  change applyRow x (fun z => ∑ s, ∑ b, ∑ j, term s b j z) = _
  rw [finite x univ (fun s z => ∑ b, ∑ j, term s b j z)]
  apply sum_congr rfl
  intro s _
  rw [finite x univ (fun b z => ∑ j, term s b j z)]
  apply sum_congr rfl
  intro b _
  rw [finite x univ (term s b)]
  apply sum_congr rfl
  intro j _
  unfold term
  rw [times x _ (fun z => C v z s b j), c]
  push_cast
  rfl

lemma flat {T : Type} (f : J → List T) (l : List J) (p : T → Prop) :
    (∀ u ∈ l.flatMap f, p u) ↔ ∀ j ∈ l, ∀ u ∈ f j, p u := by
  constructor
  · exact fun h j hj u hu => h u (List.mem_flatMap.mpr ⟨j,hj,hu⟩)
  · intro h u hu
    obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp hu
    exact h j hj u hj'

lemma mapped {T : Type} (f : J → T) (l : List J) (p : T → Prop) :
    (∀ u ∈ l.map f, p u) ↔ ∀ j ∈ l, p (f j) := by
  constructor
  · exact fun h j hj => h _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  · intro h u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    exact h j hj
end Evaluation

open Evaluation

theorem facets_iff {vs : List V} {js : List I} {A : I → Finset V} {v t q : I → ℚ}
    {x : X V t → ℝ} {ε : ℝ} (hv : ∀ i, i ∈ vs) (hj : ∀ j, j ∈ js) :
    (∀ r ∈ facets vs js A v t q, Descent.test r x ≤ (r.b:ℝ) + ε) ↔ Valid A v t q x ε := by
  simp only [facets,List.forall_mem_cons,List.forall_mem_append,flat,mapped,
    List.mem_filter,decide_eq_true_eq,hv,hj,true_and,true_implies,
    test_bound,test_low,test_high,test_rows,test_pair,test_budget]
  simp only [boundF,lowF,highF,rowF,pairF,budgetF,Rat.cast_zero,Rat.cast_one,
    Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
  constructor
  · rintro ⟨budget,rows,pairs⟩
    refine ⟨fun j => (rows j).2.2.1,fun j => (rows j).1,fun j => (rows j).2.1,
      fun j => (rows j).2.2.2,?_,budget⟩
    intro s b c
    obtain ⟨j,_,e⟩ := mem_image.mp s.property
    have eq : atRow t j = s := Subtype.ext e
    rw [← eq]
    exact pairs j b c
  · intro g
    exact ⟨g.budget,fun j => ⟨g.low j,g.high j,g.bound j,g.rows j⟩,
      fun j => g.pair (atRow t j)⟩

end Cube.Fit.Norm

