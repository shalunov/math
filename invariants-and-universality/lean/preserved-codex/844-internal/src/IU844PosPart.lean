import IU844Avoidance

/-!
Invariants and Universality, §8.4.4 (cmp:lem:pospart).
The universe, the membership structure, the internal omega, the fair law and
every datum of the quotient and its law are universally quantified.
-/
namespace IU844
universe u

/-- A raw-test-null comparison probability has a nonzero represented part. -/
theorem printed_internal_positive_part_8_4_4 :
    ∀ (M : Type u) [L.Structure M], ZF M → ∀ w : M, Omega w → AD w →
      ∀ c : M, Cantor w c → ∀ coin : M, Fair w c coin →
        ∀ Y q : M, CountableQuotient w c Y q →
          ∀ τ : M, FullProbability w Y τ → RawZero w c coin q τ →
            HasPart w c Y q τ :=
  consumer clause842

end IU844
