import IU4101PinnedCoreContinuations
import IU4101MatchingCertificate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalFreeze IU4101FreezeRoster IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101OrdinalAlphabet IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalConeAction IU4102.Native Classical
noncomputable section
namespace IU4101LimitCoordinateMatch
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 115000000
set_option maxRecDepth 24000

/-- Concrete path-coordinate certificate: if the actual raw endpoint
and the literal source/target ancestor rung are in the matching,
the matched original word records the target numeral exactly.
This is a proof about the same original guard bit, not an abstract
consistency assertion about all future completions. -/
theorem limit_proof_from_slots {P : RawPlan M} {L W x y m : M.obj}
    (trees : AddressTrees M.omega P.a L W) (hx : M.mem x P.X) (hy : M.mem y P.X)
    {r k l d w : N M} (ar : active P r) (li : IU4102.lim (rank P.I r))
    (atPath : Meets w (cp r k) (cp r l))
    (atRung : Meets w (slot P L W r (rawPath (rank P.I r) x k) d)
      (slot P L W r (rawPath (rank P.I r) y l) d))
    {b : Bool} (test : RawTest y (rank P.I r) l.v d.v m ↔ b = true) :
    CoordinateProof P L W x w (rank P.I r) l.v d.v m b := by
  let j := rank P.I r
  let p := rawPath j x k
  let q := rawPath j y l
  let a := slot P L W r p d
  let c := slot P L W r q d
  let u := rank P.I (lo a)
  have ri : rankIndex P j = r := rank_index_read ar
  have ra : M.mem j P.a := active_mem ar
  let rx := (P.raw _).mp hx
  let ry := (P.raw _).mp hy
  have fx := legal_read_old rx.family ra
  have fy := legal_read_old ry.family ra
  have gx := rx.limit _ _ fx li
  have gy := ry.limit _ _ fy li
  have pk : IU4102.val (read M x j) k.v p := legal_read_old gx k.ok
  have ql : IU4102.val (read M y j) l.v q := legal_read_old gy l.ok
  have pMap := (IU4103.typed gx pk).2
  have qMap := (IU4103.typed gy ql).2
  have here : PhysicalLocation M.omega L W j p d.v u (hi a).v := slot_locates trees ar li pMap d
  have slotEq : lo a = lo c := by simp only [a,c,slot,lo_cp]
  have rt : PhysicalLocation M.omega L W j q d.v u (hi c).v := by
    have e := slot_locates trees ar li qMap d
    change PhysicalLocation M.omega L W j q d.v (rank P.I (lo c)) (hi c).v at e
    rwa [← slotEq] at e
  have ai := active_slot trees ar li p d
  have ua : M.mem u P.a := active_mem ai
  have pin : Pinned P w j k.v l.v := ⟨ra,k,l,rfl,rfl,by rw [ri]; exact atPath⟩
  have pinRung : Pinned P w u (hi a).v (hi c).v := by
    refine ⟨ua,hi a,hi c,rfl,rfl,?_⟩
    rw [rank_index_read ai]
    have e : cp (lo a) (hi c) = c := slotEq.symm ▸ IU4101DenseMixed.pair_split c
    rw [IU4101DenseMixed.pair_split a,e]
    exact atRung
  obtain ⟨t,Wrow,nr,⟨tDom,nt,dt,cut⟩,rW,wt⟩ := rt
  have link : IU4102.rel W u t (hi c).v := ⟨_,rW,wt⟩
  have dm : M.mem d.v tDom := (dt d.v).mpr (.inr rfl)
  have eq : RawTest y j l.v d.v m ↔ IU4102.val t d.v m :=
    (rawTestDigit ry fy (ry.roster fy) ql (.inr li)).trans
      ⟨fun e => (IU4103.valPast cut).mpr ⟨dm,e⟩,fun e => ((IU4103.valPast cut).mp e).2⟩
  exact .path li d.ok pin ⟨_,fx,pk⟩ here pinRung link (eq.symm.trans test)

end IU4101LimitCoordinateMatch
