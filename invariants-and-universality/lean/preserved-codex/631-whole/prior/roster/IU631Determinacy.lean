import IU631Plays
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Iso
variable (I : Iso M Z)
open Alternating
variable {p q : Fn M}


theorem indexLift (n) : I.index (liftN n) = n := I.liftInj (I.liftIndex _)

theorem win {W A : M.obj} (e : ∀ z, M.mem z A ↔ Payload M W z)
    (first : Bool) (w : IU823.Wins L (I.out A) (player first)) : Wins M W (first = true) := by
  obtain ⟨s,hs,total,victory⟩ := w
  let f := strat first (I.inn hs)
  refine ⟨f,stratIn first _,?_⟩
  intro p q h g follows
  have turn (i : N M) : moves p q (len first i) = f (keyOf first p q i) := by
    have d := follows i
    cases first
    · rw [ite_eq_right (by decide : ¬false = true)] at d
      exact (atOdd p q i).trans d
    · rw [ite_eq_left rfl] at d
      exact (atEven p q i).trans d
  have hg := internalMoves h g
  have inside : IU823.seqCode (I.streamOf (moves p q)) ∈ L := by
    rw [← I.seq hg]
    exact I.inside _
  have follows' (n) (hn : n % 2 = player first) :
      ZFSet.pair (IU823.hist (fun j : Fin n => I.streamOf (moves p q) j.val))
        (nat (I.streamOf (moves p q) n)) ∈ s := by
    obtain ⟨i,l⟩ := whenTurn (M:=M) n hn
    obtain ⟨k,act,uniq⟩ := total n hn (fun j => I.streamOf (moves p q) j.val)
    have kf : f (keyOf first p q i) = liftN k := by
      apply pick_spec (p:=Act first (I.inn hs) (keyOf first p q i))
      · rwa [I.moveAct h g l hs,I.indexLift]
      · intro t ht
        have tk := uniq _ ((I.moveAct h g l hs t).mp ht)
        exact (I.liftIndex t).symm.trans (congrArg liftN tk)
    rw [streamOf,← l,turn,kf,I.indexLift]
    exact act
  have result := victory _ inside follows'
  rw [← I.seq hg,← I.elem,e,wholePlay h g] at result
  exact result.trans (by cases first <;> simp [player])

include I in
/-- The alternating, one-stream game determines the two-stream history game
using internal payoffs and strategies, with equality of the played prefixes. -/
theorem determinacy (ad : IU823.AD L) : AD M := by
  intro W _
  obtain ⟨A,e⟩ := payoff (M:=M) W
  have support (t) (ht : t ∈ I.out A) : ∃ r, t = IU823.seqCode r := by
    obtain ⟨z,rfl,hz⟩ := I.onto ht
    obtain ⟨a,b,rfl,_⟩ := (e _).mp hz
    exact ⟨_,I.seq (internalMoves (fnVal M a) (fnVal M b))⟩
  rcases ad _ (I.inside A) support with w|w
  · left
    simpa only [eq_self] using I.win e true w
  · right
    simpa only [Bool.false_eq_true] using I.win e false w

end Iso
end IU631FO
