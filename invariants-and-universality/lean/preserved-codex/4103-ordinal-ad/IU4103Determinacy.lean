import IU4103Stems
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

theorem countableWORealsOfAD (H : ZF V) (w : V) (hw : omega w) (ad : AD w) :
    countableWOReals w := by
  intro U bits wo
  obtain ⟨t,d,z,o,a⟩ := boardExists H hw ad
  obtain ⟨f,B,g,cat⟩ := enumerateNodes H hw a.turn
  obtain ⟨R,space⟩ := graphSpace H w w
  obtain ⟨A,pay⟩ := sep H R (queryWin f w t o U) (queryWinF 1 2 3 4 5 0)
    (push f (push w (push t (push o (fun _ => U))))) (by intro; simp only [queryWinS,push])
  obtain ⟨b,s,trn,gs,win⟩ := ad A (fun r ra => (space r).mp ((pay r).mp ra).1)
  have eq := turnsEq H hw trn a.turn
  subst b
  rcases win with yes|no
  · exact (noWinningQueries H ad a g gs bits wo
      (fun r g l => ((pay r).mp (yes r g l)).2)).elim
  · exact countableByBlocks H a g cat gs bits
      (fun r g l p => no r g l ((pay r).mpr ⟨(space r).mpr g,p⟩))

theorem countableTargetsOfEither (H : ZF V) {w Q a R θ : V}
    (hw : omega w) (ad : AD w) (hr : rules R θ)
    (cases' : countablyManyNoMaxTargets w Q a R ∨ (emb (el θ) (el w) ∧ wellOrderable R)) :
    countablyManyNoMaxTargets w Q a R :=
  cases'.elim id (fun b => secondAlternative H hr b.1 b.2 (countableWORealsOfAD H w hw ad) Q a)
end IU4103
