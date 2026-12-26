import IU1077PeriodSeparation
set_option autoImplicit false
namespace IU1077.Graded
open Presentation

theorem repeated_length (X : Word) (n : ℕ) : (repeatWord X n).length = n*X.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => rw [repeatWord,List.length_append,ih,Nat.succ_mul]

theorem repeated_at (X : Word) (n i : ℕ) (hi : i < (repeatWord X n).length) :
    (repeatWord X n)[i]? = X[i%X.length]? := by
  induction n with
  | zero => simp [repeatWord] at hi
  | succ n ih =>
    rw [repeatWord] at hi ⊢
    by_cases h : i < (repeatWord X n).length
    · rw [List.getElem?_append_left h,ih h]
    rw [List.getElem?_append_right (le_of_not_gt h)]
    rw [List.length_append] at hi
    have hu : i-(repeatWord X n).length < X.length := by omega
    have he : i%X.length = i-(repeatWord X n).length := by
      calc
        _ = (i-(repeatWord X n).length+(repeatWord X n).length)%X.length := by
          rw [Nat.sub_add_cancel (le_of_not_gt h)]
        _ = _ := by
          conv_lhs => arg 1; arg 2; rw [repeated_length]
          rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu]
    rw [he]

theorem periodic_infix {X A : Word} {n : ℕ}
    (he : List.IsInfix (repeatWord A 20) (repeatWord X n)) :
    cyclicTwenty X A.length := by
  obtain ⟨s,t,hs⟩ := he
  have at_pos (i : ℕ) (hi : i < 20*A.length) :
      X[(s.length+i)%X.length]? = A[i%A.length]? := by
    have h₁ : i < (repeatWord A 20).length := by rwa [repeated_length]
    have h₂ : s.length+i < (repeatWord X n).length := by
      rw [← hs,List.length_append,List.length_append]
      omega
    rw [← repeated_at X n _ h₂,← hs,
      List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,repeated_at _ _ _ h₁]
  refine ⟨s.length,?_⟩
  intro i hi
  rw [Nat.add_assoc,at_pos _ (by omega),at_pos _ (by omega),Nat.add_mod_right]

/-- No choice of cyclic cut or number of repetitions can produce the
twentieth power required by the graded disk argument. -/
theorem no_periodic_infix (k n : ℕ) (A : Word) (ha : 0 < A.length) (hb : A.length ≤ k) :
    ¬ List.IsInfix (repeatWord A 20) (repeatWord (tape (20*k+1)) n) :=
  fun h => no_cyclic_twenty ha (by omega) (periodic_infix h)

namespace Parameters
variable (P : Parameters)

def disk_failure : Prop :=
  ∃ (k : ℕ) (d : Disk P.Label),
    boundary P.relator d = spell (repeatWord (tape (20*k+1)) P.p.val) ∧
    (∀ j ∈ complexity P.rank d, j ≤ k) ∧
    ∀ (n : ℕ) (A : Word), 0 < A.length → A.length ≤ k →
      ¬ List.IsInfix (repeatWord A 20) (repeatWord (tape (20*k+1)) n)

theorem finite_disk (h : Finite P.Label) : P.disk_failure := by
  obtain ⟨k,hk,_⟩ := P.periodic_obstruction (Or.inr h)
  have hm : spell (repeatWord (tape (20*k+1)) P.p.val) ∈ below P.relator P.rank (k+1) := by
    rw [← P.before,spell_repeat]
    apply (QuotientGroup.eq_one_iff _).mp
    change P.q k _ = 1
    rw [map_pow]
    exact hk
  obtain ⟨d,hd,hr⟩ := lower_disk _ _ hm
  exact ⟨k,d,hd,fun j hj => Nat.le_of_lt_succ (hr j hj),no_periodic_infix k⟩

end Parameters
end IU1077.Graded
