import IU892CutGap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w mu c a b v k : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

include hc hm in
theorem interval_estimate (ck : Closed k c w) (atom : NoPointMass mu k c w) (fine : Fine mu k w)
    (i j : N B) (j0 : 0 < j)
    (ha : LowerCut a mu k w i.v j.v) (hv : LowerCut v mu k w (S i).v j.v)
    (db : DiffSet b v a) : ¬ PositiveAt mu b (1 : N B).v j.v := by
  intro pos
  have aB := closed_borel Z hw hc (ha.closed Z hw hc hm ck)
  have vB := closed_borel Z hw hc (hv.closed Z hw hc hm ck)
  have kB := closed_borel Z hw hc ck
  have bB := vB.relative_diff Z aB db
  have pk : PositiveAt mu k i.v j.v := by
    by_contra neg
    have eb : EmptySet b := by
      intro x xb
      obtain ⟨xv,xa⟩ := (db x).mp xb
      have xk := ((hv _).mp xv).1
      exact xa ((ha x).mpr ⟨xk,fun u r t =>
        neg (hm.mono Z hw (r.borel Z hw hc ck (ck.1 _ xk)) kB
          (fun _ s => ((r _).mp s).1) t)⟩)
    exact null_avoid hm (empty_closed_null Z hw hc hm eb).2 pos
  have union : JoinSet v a b := by
    intro x
    rw [db x]
    constructor
    · intro xv
      exact (Classical.em (x ∈ₘ a)).imp_right (fun h => ⟨xv,h⟩)
    rintro (xa|⟨xv,_⟩)
    · obtain ⟨xk,n⟩ := (ha x).mp xa
      exact (hv _).mpr ⟨xk,fun t r p => n t r (pos_down Z hw hm j0 (.inr (IU823FO.next i)) p)⟩
    exact xv
  obtain ⟨m,l,l0,hgap,pm⟩ := pos_gap Z hw hm pos
  obtain ⟨p,lo,hi⟩ := shift_gap i hgap
  have d0 := time_pos j0 l0
  have small : p = 0 ∨ PositiveAt mu a p.v (times j l).v := by
    refine lo.imp_right fun lt => ?_
    apply (lower_estimate Z hw hc hm ck atom fine i j p _ j0 d0 ha).mpr
    refine ⟨pos_down Z hw hm d0 (.inr lt) ((pos_scale Z hw hm i j l j0 l0).mpr pk),?_⟩
    have t := times_lt j0 lt
    rw [times_rotate i,times_assoc] at t
    exact t
  have big := (pos_scale Z hw hm m l j l0 j0).mpr pm
  rw [times_comm l j] at big
  have t := times_lt j0 hi
  rw [times_rotate (S i),times_assoc] at t
  exact hv.upper Z hw hc hm ck atom
    (sum_above Z hw hm aB bB (fun y ya yb => ((db y).mp yb).2 ya)
      union _ _ _ _ _ j0 d0 small big t)

#check interval_estimate
#print axioms interval_estimate
end IU892Transfer
