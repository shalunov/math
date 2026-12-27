import IU882CoinConflict

open IU823FO
namespace IU882
universe u

/-- Invariants and Universality, Theorem 8.8.2 (inv:t:upper).
One and the same U bounds Martin, all category translates and
all finite or internally countable random products, strictly. -/
theorem printed_common_strict_upper_bound_8_8_2 (M : Model.{u}) (ad : AD M) : Common M := by
  obtain ⟨μ,l,_⟩ := IU862.Native.Bridge.native_fair_existsUnique ad
  rcases Fair.boundary ad with h|d|k
  · exact h
  · exact (Coin.no_undecided ad l d).elim
  · exact (Coin.no_conflict ad l k).elim

end IU882
