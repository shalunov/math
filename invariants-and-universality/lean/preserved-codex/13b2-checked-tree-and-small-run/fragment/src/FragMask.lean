import FragDigits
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

theorem sample (V : ZFCModel.{0}) (n a : Nat) :
    ∃ x, V.sub x (numeral V n) ∧ ∀ i < n, a.testBit i = true ↔ V.mem (numeral V i) x := by
  induction n with
  | zero => exact ⟨V.empty,fun _ h => (V.laws.empty_spec _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨x,m,k⟩ := ih
    have lo : V.sub x (numeral V (n+1)) :=
      fun i h => (V.mem_succ _ _).mpr (.inl (m i h))
    by_cases e : a.testBit n = true
    · refine ⟨V.adjoin x (numeral V n),?_,?_⟩
      · intro i h
        exact (V.mem_succ _ _).mpr (((V.adjoin_iff _ _ _).mp h).imp (m _) id)
      intro i h
      rw [V.adjoin_iff]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|rfl
      · exact (k _ l).trans (or_iff_left (distinct V l)).symm
      exact iff_of_true e (.inr rfl)
    refine ⟨x,lo,?_⟩
    intro i h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|rfl
    · exact k _ l
    exact iff_of_false e fun p => by
      obtain ⟨j,r,b⟩ := (below V _ _).mp (m _ p)
      exact distinct V r b.symm

theorem low (p : Mask V d x a') (q : Mask V d y b') (h : n ≤ d) :
    MatchesWord V x y (numeral V n) ↔ a' % 2^n = b' % 2^n := by
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases k : i < n
    · have k' := lt_of_lt_of_le k h
      simp only [decide_eq_true k,Bool.true_and]
      exact Bool.eq_iff_iff.mpr ((p.2 _ k').trans
        ((e _ (lower _ k)).trans (q.2 _ k').symm))
    simp [k]
  intro e i m
  obtain ⟨j,k,rfl⟩ := (below V _ _).mp m
  have r := congrArg (fun a : Nat => a.testBit j) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true k,Bool.true_and] at r
  have k' := lt_of_lt_of_le k h
  rw [← p.2 j k',← q.2 j k',r]

theorem same (p : Mask V n x a') (q : Mask V n y b') :
    MatchesWord V x y (numeral V n) ↔ a' = b' := by
  simpa only [Nat.mod_eq_of_lt p.1,Nat.mod_eq_of_lt q.1] using low p q (le_refl n)

theorem sample_mask (V : ZFCModel.{0}) (h : a' < 2^n) :
    ∃ x, V.mem x (C V) ∧ V.sub x (numeral V n) ∧ Mask V n x a' := by
  obtain ⟨x,m,p⟩ := sample V n a'
  exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ b =>
    V.omega_ord.1 _ (natural V n) _ (m _ b)),m,h,p⟩
end Bits

end IU13B2.Dyadic.Fragment
