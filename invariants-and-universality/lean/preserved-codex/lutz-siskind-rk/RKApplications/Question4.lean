import IUPrintedDegreeLaws855Fused

/-!
# Lutz–Siskind Question 4

InvariantChoice.tex, §8.3, inv:rkunique. Both maps are functions on
the quotient of Cantor space by actual Turing equivalence.
-/

namespace InvariantsUniversality.InvariantChoice.LutzSiskind

open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.ConeDichotomy

/-- The two witnesses of weak Rudin–Keisler equivalence force equality. -/
theorem question4_maps (ad : FullHistoryNaturalAD) (W : Ultrafilter Degree)
    (F G : DegreeMap)
    (forward : (martin (actualConeGames_of_fullHistoryAD ad)).map F = W)
    (backward : W.map G = martin (actualConeGames_of_fullHistoryAD ad)) :
    W = martin (actualConeGames_of_fullHistoryAD ad) := by
  obtain ⟨alternative, _, dominating, stable⟩ := printed_cone_dichotomy_8_1_1 ad F
  rcases alternative with h | h
  · exact forward.symm.trans (dominating h)
  · apply False.elim
    apply (stable h).1.2
    exact ⟨G, (congrArg (fun U : Ultrafilter Degree => U.map G) forward).trans backward⟩

/-- Martin measure is the unique degree ultrafilter in its weak RK class. -/
theorem question4 (ad : FullHistoryNaturalAD) (W : Ultrafilter Degree) :
    let M := martin (actualConeGames_of_fullHistoryAD ad)
    ((∃ F : DegreeMap, M.map F = W) ∧ (∃ G : DegreeMap, W.map G = M)) ↔ W = M := by
  intro M
  constructor
  · rintro ⟨⟨F, hF⟩, ⟨G, hG⟩⟩
    exact question4_maps ad W F G hF hG
  · intro h
    rw [h]
    exact ⟨⟨id, Ultrafilter.map_id M⟩, ⟨id, Ultrafilter.map_id M⟩⟩

end InvariantsUniversality.InvariantChoice.LutzSiskind
