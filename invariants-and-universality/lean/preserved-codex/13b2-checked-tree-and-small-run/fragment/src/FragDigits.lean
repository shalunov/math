import FragRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

namespace Bits
open Cross (numeral)
variable {n d m a' b' : Nat} {s u v : V.obj}

theorem natural (V : ZFCModel.{0}) (n : Nat) : V.mem (numeral V n) V.omega := by
  induction n with
  | zero => exact V.laws.infinity.1.1
  | succ n ih => exact V.laws.infinity.1.2 _ ih

theorem lower (V : ZFCModel.{0}) (h : m < n) : V.mem (numeral V m) (numeral V n) := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [numeral,V.mem_succ]
    exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp ih (congrArg (numeral V))

theorem below (V : ZFCModel.{0}) (n : Nat) (i : V.obj) :
    V.mem i (numeral V n) ↔ ∃ j, j < n ∧ i = numeral V j := by
  refine ⟨?_,fun ⟨j,h,e⟩ => e.symm ▸ lower V h⟩
  induction n with
  | zero => exact fun h => (V.laws.empty_spec _ h).elim
  | succ n ih =>
    intro h
    rcases (V.mem_succ _ _).mp h with p|e
    · obtain ⟨j,b,c⟩ := ih p
      exact ⟨j,Nat.lt_succ_of_lt b,c⟩
    exact ⟨n,Nat.lt_succ_self _,e⟩

theorem distinct (V : ZFCModel.{0}) (h : m < n) : numeral V m ≠ numeral V n := by
  intro e
  have k := lower V h
  rw [e] at k
  have mem : V.mem (numeral V n) (V.singleton (numeral V n)) :=
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨i,t,l⟩ := V.laws.foundation _ (nonempty_set mem)
  have eq : i = numeral V n := ((V.laws.pair_spec _ _ _).mp t).elim id id
  subst i
  exact l _ k mem

def Mask (V : ZFCModel.{0}) (n : Nat) (x : V.obj) (a : Nat) :=
  a < 2^n ∧ ∀ i < n, a.testBit i = true ↔ V.mem (numeral V i) x

theorem mask (V : ZFCModel.{0}) (n : Nat) (x : V.obj) : ∃ a, Mask V n x a := by
  induction n with
  | zero => exact ⟨0,by decide,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨a,k,b⟩ := ih
    by_cases e : V.mem (numeral V n) x
    · refine ⟨2^n+a,by rw [pow_succ]; omega,?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
      · rw [Nat.testBit_two_pow_add_gt l]
        exact b _ l
      rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow k]
      exact iff_of_true rfl e
    refine ⟨a,by rw [pow_succ]; omega,?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
    · exact b _ l
    rw [Nat.testBit_lt_two_pow k]
    exact iff_of_false (by decide) e
end Bits

end IU13B2.Dyadic.Fragment
