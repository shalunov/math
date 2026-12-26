import IU823BoardCode
import IU823FusionCode

noncomputable section
namespace IU823
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.DegreeObstructions

/-- §8.2.3, eventual membership in ideals, for the internal reals of a
transitive model of ZF + AD. The domain and nonemptiness clauses are
retained even though the argument uses only the displayed closure laws. -/
theorem printed_eventual_membership_8_2_3
    (M : U) (zf : TransitiveZF M) (ad : AD M)
    (I : R M → U)
    (internal : ZFSet.range (fun x : R M =>
      ZFSet.pair (IU1082.real x.val) (I x)) ∈ M)
    (hsub : ∀ x : R M, ∀ d ∈ I x,
      ∃ a : R M, d = deg M a.val)
    (hne : ∀ x : R M, ∃ a : R M, deg M a.val ∈ I x)
    (hdown : ∀ x a b : R M,
      ActualTuringLe a.val b.val →
      deg M b.val ∈ I x → deg M a.val ∈ I x)
    (hjoin : ∀ x a b : R M,
      deg M a.val ∈ I x → deg M b.val ∈ I x →
      deg M (MissingMass.join (a.val, b.val)) ∈ I x)
    (heventual : ∀ r : R M, ∃ b : R M, ∀ x : R M,
      ActualTuringLe b.val x.val → deg M r.val ∈ I x) :
    ∃ c : R M, ∀ x : R M,
      ActualTuringLe c.val x.val → deg M x.val ∈ I x := by
  clear hsub hne
  obtain ⟨W,hW,hall,hbad⟩ := game_set zf (I:=I) internal
  rcases ad W hW hall with h|h
  · obtain ⟨s,hs,win⟩ := Wins.response zf h
    exact (no_I zf I heventual s hs fun p hp hf =>
      (hbad p hp).mp ((win p hp hf).mpr rfl)).elim
  · obtain ⟨s,hs,win⟩ := Wins.response zf h
    exact winning_cone zf I hdown hjoin s hs fun p hp hf hb =>
      Nat.one_ne_zero ((win p hp hf).mp ((hbad p hp).mpr hb))

end IU823

#check IU823.printed_eventual_membership_8_2_3
#print axioms IU823.printed_eventual_membership_8_2_3
