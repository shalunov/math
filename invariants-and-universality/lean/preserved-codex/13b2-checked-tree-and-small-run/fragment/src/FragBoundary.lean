import FragPrefix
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

variable {l : List Formula}

def Nonstandard (V : ZFCModel.{0}) (b : V.obj) :=
  V.mem b V.omega ∧ ∀ n, b ≠ numeral V n

theorem beyond (h : Nonstandard V b) (n : Nat) : V.mem (numeral V n) b := by
  rcases V.omega_ord.2.2 _ _ (natural V n) h.1 with k|k|k
  · exact (h.2 n k.symm).elim
  · exact k
  obtain ⟨j,_,a⟩ := (below _ _ _).mp k
  exact (h.2 j a).elim

theorem no_width (h : Nonstandard V b) :
    ¬ ∃ code : V.obj → Nat, ∀ i j, V.mem i V.omega → V.mem j V.omega →
      V.mem i j → code i < code j := by
  rintro ⟨code,inc⟩
  have lo (n : Nat) : n ≤ code (numeral V n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
        (inc _ _ (natural V n) (natural V (n+1)) (lower V (Nat.lt_succ_self n))))
  exact (Nat.not_lt_of_ge (lo (code b))) (inc _ _ (natural V _) h.1 (beyond h _))

theorem collision (u : Slice V H A T f l) (h : Nonstandard V b) :
    V.mem V.empty (V.app f (C V)) ∧ V.mem (V.singleton b) (V.app f (C V)) ∧
    V.empty ≠ V.singleton b ∧
    ∀ n, MatchesWord V V.empty (V.singleton b) (numeral V n) := by
  have z := u.d.hull.digits _ h.1
  have y := (u.d.pair_members (u.d.hull.pairs _ _ z z)).1
  have w : V.mem (V.singleton b) (C V) := by
    apply (V.laws.power_spec _ _).mpr
    intro i m
    have e : i = b := ((V.laws.pair_spec _ _ _).mp m).elim id id
    exact e.symm ▸ h.1
  have old (x) (a : V.mem x A) (c : V.mem x (C V)) : V.mem x (V.app f (C V)) :=
    (u.d.graph.image u.tapes).mpr ⟨_,a,c,u.d.real c a⟩
  refine ⟨old _ (u.d.hull.digits _ V.laws.infinity.1.1) (zero_real V),old _ y w,?_,?_⟩
  · intro k
    have m : V.mem b (V.singleton b) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
    exact V.laws.empty_spec _ (k.symm ▸ m)
  intro n i m
  obtain ⟨j,_,rfl⟩ := (below _ _ _).mp m
  exact iff_of_false (V.laws.empty_spec _) fun a =>
    h.2 j (((V.laws.pair_spec _ _ _).mp a).elim id id).symm

theorem no_tape (u : Slice V H A T f l) (h : Nonstandard V b) :
    ¬ ∃ code : V.obj → Nat → Bool,
      (∀ x, V.mem x (V.app f (C V)) → ∀ n, code x n = true ↔ V.mem (numeral V n) x) ∧
      ∀ x y, V.mem x (V.app f (C V)) → V.mem y (V.app f (C V)) → code x = code y → x = y := by
  rintro ⟨code,read,inj⟩
  obtain ⟨e,w,n,k⟩ := collision u h
  apply n
  apply inj _ _ e w
  funext i
  exact Bool.eq_iff_iff.mpr ((read _ e i).trans
    ((k (i+1) _ (lower V (Nat.lt_succ_self i))).trans (read _ w i).symm))
end Bits

end IU13B2.Dyadic.Fragment
