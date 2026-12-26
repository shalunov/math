import IU632Factorial

/-! Factorial division on the model's naturals. The denominator is
positive, so the product equation determines a unique quotient. -/
open IU823FO
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000

def factorial (n : N M) := ways n n

theorem factorial_zero : factorial (0 : N M) = 1 := ways_zero _
theorem factorial_succ (n : N M) : factorial (S n) = mulN (S n) (factorial n) :=
  ways_ss _ _

theorem ways_factorial {n k : N M} (h : k ≤ n) :
    mulN (ways n k) (factorial (cut n k)) = factorial n := by
  apply D.ind (r:=fun j => ∀ m, j ≤ m →
    mulN (ways m j) (factorial (cut m j)) = factorial m) _ _ _ k n h
  · unfold factorial
    repeat' first | with_reducible apply num_mulN | with_reducible apply num_ways
                  | with_reducible apply Num.cut | fo2
  · intro m _
    rw [ways_zero,cut0,one_mulN]
  intro j ih m hm
  rcases casesN m with rfl|⟨l,rfl⟩
  · exact (lt0 _ (Sle.mp hm)).elim
  rw [ways_ss,cutss,mulN_assoc,ih l (ltS.mp (Sle.mp hm)),factorial_succ]

theorem factorial_pos (n : N M) : 0 < factorial n := by
  apply D.ind (r:=fun i => 0 < factorial i) _ _ _ n
  · unfold factorial
    repeat' first | with_reducible apply num_ways | fo2
  · rw [factorial_zero]; exact next _
  intro i ih
  rw [factorial_succ]
  rcases casesN (factorial i) with h|⟨j,h⟩
  · exact (ne_of_lt ih h.symm).elim
  rw [h,mulN_succ]
  exact tll (ltS.mpr (zle i)) (leQ _ _)

private theorem mulN_strict {a b c : N M} (h : a < b) (p : 0 < c) :
    mulN a c < mulN b c := by
  have mono (j : N M) : mulN a j ≤ mulN b j := by
    apply D.ind (r:=fun i => mulN a i ≤ mulN b i) _ _ _ j
    · repeat' first | with_reducible apply num_mulN | fo2
    · rw [mulN_zero,mulN_zero]; exact refl _
    intro i ih
    rw [mulN_succ,mulN_succ]
    exact ll (monoL _ ih) (monoR _ (le_of_lt h))
  rcases casesN c with rfl|⟨i,rfl⟩
  · exact (lt0 _ p).elim
  rw [mulN_succ,mulN_succ]
  exact llt (monoL _ (mono i)) (strictR _ h)

theorem ways_unique {n k q : N M} (h : k ≤ n)
    (e : mulN q (factorial (cut n k)) = factorial n) : q = ways n k := by
  have eq := e.trans (ways_factorial h).symm
  have p := factorial_pos (cut n k)
  exact anti ((total _ _).resolve_right fun b => ne_of_lt (mulN_strict b p) eq.symm)
    ((total _ _).resolve_right fun b => ne_of_lt (mulN_strict b p) eq)

end InvariantsUniversality.Chapter6.InternalJ
