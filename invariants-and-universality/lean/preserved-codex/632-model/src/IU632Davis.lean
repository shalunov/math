import IU632DavisFirst
import IU632DavisSecond

/-! The countability dichotomy for internal sets of reals, from the
model's determinacy for the Davis payoff. -/
open IU16410 IU823FO
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}

theorem davis (ad : AD M) {U : M.obj} (hU : sub M.mem U (cantor M)) :
    Embeds M U M.omega ∨ Embeds M (cantor M) U := by
  obtain ⟨W, hp, he⟩ := Davis.payoff M U
  rcases ad W hp with ⟨s, hs, win⟩ | ⟨s, hs, win⟩
  · right
    apply Davis.first_wins hs
    intro p q a b e
    exact (he p q a b).mp ((win p q a b (fun i => by simpa using e i)).mpr trivial)
  · left
    apply Davis.second_wins hU hs
    intro p q a b e z
    exact (win p q a b (fun i => by simpa using e i)).mp ((he p q a b).mpr z)

end InvariantsUniversality.Chapter6.InternalJ
