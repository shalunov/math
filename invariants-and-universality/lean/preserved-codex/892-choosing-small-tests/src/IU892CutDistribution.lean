import IU892FirstPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu a k : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

theorem plus_one (i : N B) : plus i 1 = S i :=
  (IU823FO.ps i 0).trans (congrArg _ (IU823FO.p0 i))

/- The sublevel set of the cumulative map has mass min(μ(k),i/j),
tested against every internal rational p/q. -/
include hc hm in
theorem lower_estimate (ck : Closed k c w) (atom : NoPointMass mu k c w) (fine : Fine mu k w)
    (i j p q : N B) (j0 : 0 < j) (q0 : 0 < q) (h : LowerCut a mu k w i.v j.v) :
    PositiveAt mu a p.v q.v ↔ PositiveAt mu k p.v q.v ∧ times p j < times i q := by
  have aB := closed_borel Z hw hc (h.closed Z hw hc hm ck)
  have kB := closed_borel Z hw hc ck
  constructor
  · intro t
    exact ⟨hm.mono Z hw aB kB (fun _ l => ((h _).mp l).1) t,
      (IU823FO.split_lt _ _).resolve_right fun l =>
        h.upper Z hw hc hm ck atom (pos_le Z hw hm j0 l t)⟩
  rintro ⟨pos,lt⟩
  by_contra bad
  have ne : ∃ x, x ∈ₘ k ∧ ¬ x ∈ₘ a := by
    by_contra H
    apply bad
    refine hm.mono Z hw kB aB (fun x xk => ?_) pos
    exact Classical.byContradiction fun xa => H ⟨x,xk,xa⟩
  obtain ⟨n,nw,bd⟩ := fine _ (times q j).ok
  obtain ⟨x,s,v,b,xk,xa,ws,gs,cv,init,ex⟩ := initial_excess Z hw hc ck ne nw
  have pb : PositiveAt mu b i.v j.v := by
    by_contra npos
    apply xa
    refine (h x).mpr ⟨xk,fun d u => ?_⟩
    obtain rfl := Z.ext fun z => (u z).trans (init z).symm
    exact npos
  have t := (pos_scale Z hw hm i j q j0 q0).mpr pb
  rw [times_comm j q] at t
  have hpos := pos_down Z hw hm (time_pos q0 j0) (IU823FO.Sle.mpr lt) t
  obtain ⟨u,du⟩ := Z.diff b a
  obtain ⟨r,hr⟩ := Z.join a u
  have bB := init.borel Z hw hc ck (ck.1 _ xk)
  have uB := bB.relative_diff Z aB du
  have uv : Sub u v := fun y yu => ex y ((du _).mp yu).1 ((du _).mp yu).2
  have br : Sub b r := by
    intro y yb
    apply (hr y).mpr
    by_cases ya : y ∈ₘ a
    · exact .inl ya
    exact .inr ((du _).mpr ⟨yb,ya⟩)
  have bound := sum_bound Z hw hm aB uB (fun y ya yu => ((du y).mp yu).2 ya)
    hr (times p j) 1 (times q j) (fun P => bad ((pos_scale Z hw hm p q j q0 j0).mp P))
    (fun P => bd _ _ ws gs cv _ (one_spec Z hw) (hm.mono Z hw uB (cv.borel Z kB ws) uv P))
  rw [plus_one Z hw] at bound
  exact bound (hm.mono Z hw bB (BorelSet.join hr aB uB) br hpos)

#check lower_estimate
#print axioms lower_estimate
end IU892Transfer
