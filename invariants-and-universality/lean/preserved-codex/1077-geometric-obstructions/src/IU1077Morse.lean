import IU1077StageWords
set_option autoImplicit false
namespace IU1077.Graded
open Presentation

/-- Positive binary words of any prescribed length. -/
def morse (n : ℕ) : Bool :=
  if n = 0 then false else if n%2 = 0 then morse (n/2) else !(morse (n/2))
termination_by n
decreasing_by all_goals omega

@[simp] theorem double (n : ℕ) : morse (2*n) = morse n := by
  by_cases h : n = 0
  · simp [h]
  rw [morse,ite_eq_right (by omega),ite_eq_left (by omega),show 2*n/2 = n by omega]
@[simp] theorem odd (n : ℕ) : morse (2*n+1) = !(morse n) := by
  rw [morse,ite_eq_right (by omega),ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

theorem even_diff {n : ℕ} (he : n%2 = 0) : morse n ≠ morse (n+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := ⟨n/2,by omega⟩
  simp

theorem halve {n m : ℕ} (h : morse n = morse (n+2*m)) :
    morse (n/2) = morse (n/2+m) := by
  by_cases he : n%2 = 0
  · obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := ⟨n/2,by omega⟩
    rw [show 2*k/2=k by omega]
    rwa [← Nat.mul_add,double,double] at h
  obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
  rw [show (2*k+1)/2=k by omega]
  rw [show 2*k+1+2*m=2*(k+m)+1 by omega,odd,odd] at h
  simpa using h

theorem no_four (m : ℕ) (hm : 0 < m) (s : ℕ) :
    ¬ ∀ i < 3*m, morse (s+i) = morse (s+i+m) := by
  induction m using Nat.strong_induction_on generalizing s with
  | h m ih =>
    intro h
    by_cases he : m%2 = 0
    · obtain ⟨k,rfl⟩ : ∃ k, m = 2*k := ⟨m/2,by omega⟩
      apply ih k (by omega) (by omega) (s/2)
      intro i hi
      have hh := halve (h (2*i) (by omega))
      rwa [show (s+2*i)/2=s/2+i by omega] at hh
    have change_bit (i : ℕ) (hi : i < m) : morse (s+i+1) = !(morse (s+i)) := by
      have hn : morse (s+i) ≠ morse (s+i+1) := by
        by_cases he' : (s+i)%2 = 0
        · exact even_diff he'
        rw [h i (by omega),add_assoc s i 1,h (i+1) (by omega),
          show s+(i+1)+m=s+i+m+1 by omega]
        exact even_diff (by omega)
      cases a : morse (s+i) <;> cases b : morse (s+i+1) <;> simp_all only [ne_eq,not_true_eq_false,
        Bool.not_true,Bool.not_false]
    have alt (i : ℕ) (hi : i ≤ m) :
        morse (s+i) = if i%2 = 0 then morse s else !(morse s) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← add_assoc,change_bit i (by omega),ih (by omega)]
        split <;> split <;> first | omega | simp
    have h0 := h 0 (by omega)
    rw [Nat.add_zero,alt m le_rfl,ite_eq_right he] at h0
    exact (by simp at h0)

def tape (n : ℕ) : Word :=
  List.ofFn fun j : Fin n => ((if morse j.val then 1 else 0),true)

@[simp] theorem tape_length (n : ℕ) : (tape n).length = n := List.length_ofFn

theorem tape_bit (n j : ℕ) (hj : j < (tape n).length) :
    decide ((tape n)[j].1 = 1) = morse j := by
  simp only [tape,List.getElem_ofFn]
  cases morse j <;> decide

/-- A cyclic subword has period m over twenty consecutive copies.
Indexing modulo the base word allows arbitrary cuts and repetitions. -/
def cyclicTwenty (w : Word) (m : ℕ) : Prop :=
  ∃ s : ℕ, ∀ i < 19*m, w[(s+i)%w.length]? = w[(s+i+m)%w.length]?

theorem no_cyclic_twenty {n m : ℕ} (hm : 0 < m) (hn : 20*m ≤ n) :
    ¬ cyclicTwenty (tape n) m := by
  rintro ⟨s,h⟩
  have hn' : 0 < n := by omega
  have he (i : ℕ) (hi : i < 19*m) :
      morse ((s+i)%n) = morse ((s+i+m)%n) := by
    specialize h i hi
    rw [tape_length,List.getElem?_eq_getElem (by rw [tape_length]; exact Nat.mod_lt _ hn'),
      List.getElem?_eq_getElem (by rw [tape_length]; exact Nat.mod_lt _ hn'),Option.some.injEq] at h
    rw [← tape_bit n _ (by rw [tape_length]; exact Nat.mod_lt _ hn'),
       ← tape_bit n _ (by rw [tape_length]; exact Nat.mod_lt _ hn'),h]
  let t := s%n
  have ht : t < n := Nat.mod_lt _ hn'
  by_cases ha : t+4*m ≤ n
  · apply no_four m hm t
    intro i hi
    specialize he i (by omega)
    rw [← Nat.mod_add_mod s n _,Nat.add_assoc s i m,← Nat.mod_add_mod s n _] at he
    rw [Nat.mod_eq_of_lt (show t+i<n by omega),
      Nat.mod_eq_of_lt (show t+(i+m)<n by omega),← Nat.add_assoc] at he
    exact he
  apply no_four m hm 0
  intro i hi
  specialize he (n-t+i) (by omega)
  rw [← Nat.mod_add_mod s n _,Nat.add_assoc s _ m,← Nat.mod_add_mod s n _] at he
  rw [show s%n+(n-t+i)=i+n by omega,show s%n+(n-t+i+m)=i+m+n by omega,
    Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt (show i<n by omega),
    Nat.mod_eq_of_lt (show i+m<n by omega)] at he
  simpa using he
end IU1077.Graded
