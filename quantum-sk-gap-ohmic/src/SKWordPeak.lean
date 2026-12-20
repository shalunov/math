module
public import SKWordMirror

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
open Matrix
open scoped Pointwise
variable {S : Set (SpinMat n)} {k l r : ℕ} {b : ℝ}

theorem many_pairs {X : SpinMat n} (x : X ∈ S) (y : star X ∈ S) (l : ℕ) :
    (star X*X)^l ∈ S^(l+l) := by
  have e : star X*X ∈ S^2 := words_join (k:=1) (l:=1) (by simpa using y) (by simpa using x)
  rw [← two_mul, pow_mul]
  exact words_const e _

theorem peak_run (s : ∀ X ∈ S, star X ∈ S) (cap : ∀ X ∈ S^(k+k), realTr X ≤ b)
    {M : SpinMat n} (m : M ∈ S^(k+k)) (e : realTr M = b) (i : ℕ) (h : 2^i ≤ k) :
    ∃ X ∈ S, ∃ T ∈ S^(k+k-(2^i+2^i)), realTr ((star X*X)^(2^i)*T) = b := by
  induction i with
  | zero =>
    rw [pow_zero] at h ⊢
    rw [show k+k=1+(k+k-1) by omega] at m
    obtain ⟨X,x,R,r,rfl⟩ := words_split m
    obtain ⟨T,t,g⟩ := peak_double s cap x r e h (by omega)
    rw [pow_one] at x
    refine ⟨X,x,T,?_,by rw [pow_one];exact g⟩
    rwa [show k+k-(1+1)=(k-1)+(k-1) by omega]
  | succ i ih =>
    rw [pow_succ,mul_two] at h ⊢
    obtain ⟨X,x,T,t,f⟩ := ih (by omega)
    obtain ⟨R,r,g⟩ := peak_double s cap (many_pairs x (s _ x) _) t f h (by omega)
    refine ⟨X,x,R,?_,?_⟩
    · rw [show k+k-(2^i+2^i+(2^i+2^i))=(k-(2^i+2^i))+(k-(2^i+2^i)) by omega]
      exact r
    · rw [star_pow,star_mul,star_star,← pow_add] at g
      exact g

theorem word_bound (f : S.Finite) (s : ∀ X ∈ S, star X ∈ S)
    (j : ℕ) (p : ∀ X ∈ S, realTr ((star X*X)^(2^j)) ≤ b)
    {M : SpinMat n} (m : M ∈ S^(2^j+2^j)) : realTr M ≤ b := by
  let z := words_finite f (2^j+2^j)
  obtain ⟨Y,y,q⟩ := Finset.exists_max_image z.toFinset realTr ⟨M,z.mem_toFinset.mpr m⟩
  have r : ∀ X ∈ S^(2^j+2^j), realTr X ≤ realTr Y :=
    fun X x => q X (z.mem_toFinset.mpr x)
  obtain ⟨X,x,T,t,g⟩ := peak_run s r (z.mem_toFinset.mp y) rfl j le_rfl
  rw [tsub_self,pow_zero,Set.mem_one] at t
  rw [t,mul_one] at g
  exact (r M m).trans (g.symm.trans_le (p _ x))

theorem pair_power_cyclic (A B : SpinMat n) (m : ℕ) :
    realTr ((A*B)^m) = realTr ((B*A)^m) := by
  cases m with
  | zero => simp
  | succ m =>
    have e (r : ℕ) : (A*B)^r * A = A * (B*A)^r := by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ,← mul_assoc, mul_assoc _ B A,ih,mul_assoc,pow_succ]
    rw [pow_succ,← mul_assoc,e,realTr,trace_mul_cycle,pow_succ',realTr]

theorem two_color (A : SpinMat n) (j p q : ℕ) (l : p+q=2^j+2^j) :
    realTr (A^p * (star A)^q) ≤ realTr ((star A*A)^(2^j)) := by
  let V : Set (SpinMat n) := {A,star A}
  have a : A ∈ V := by simp [V]
  have c : star A ∈ V := by simp [V]
  have m := words_join (words_const a p) (words_const c q)
  rw [l] at m
  refine word_bound (by simp [V]) ?_ j ?_ m
  · intro X x
    rcases (show X=A ∨ X=star A by simpa [V] using x) with rfl|e
    · exact c
    · rw [e,star_star];exact a
  · intro X x
    rcases (show X=A ∨ X=star A by simpa [V] using x) with e|e
    · rw [e]
    · rw [e,star_star];exact (pair_power_cyclic ..).le

-- REPORTS
end SK
end
end
#check SK.many_pairs
#print axioms SK.many_pairs
#check SK.peak_run
#print axioms SK.peak_run
#check SK.word_bound
#print axioms SK.word_bound
#check SK.pair_power_cyclic
#print axioms SK.pair_power_cyclic
#check SK.two_color
#print axioms SK.two_color
