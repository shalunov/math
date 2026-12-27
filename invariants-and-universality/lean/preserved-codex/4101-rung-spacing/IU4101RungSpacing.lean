import IU4101FrozenAncestors
import IU4102TripleRanks

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload IU4101LimitMarkerDigits IU4101LimitLocation
open IU4101PhysicalFreeze IU4101FrozenAncestors IU4102.Native Classical
noncomputable section
namespace IU4101RungSpacing
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 65000000
set_option maxRecDepth 16000

theorem base_has_no_predecessor {b : M.obj} (base : IU4102.void b ∨ IU4102.lim b)
    {a : M.obj} (s : IU4102.succ a b) : False := by
  rcases base with z|l
  · exact z a (IU4103.succMem s)
  · exact l.2 ⟨a,s⟩

theorem run_step {z b t f : M.obj} (run : TripleRun M.omega t z b f) (n : N M) :
    TripleSucc (read M f n.v) (read M f (S n).v) :=
  run.2.2 _ _ _ _ (original_succ n) (legal_read_old run.1 n.ok)
    (legal_read_old run.1 (S n).ok)

/-- An adjacency of two actual three-successor updates cancels to
    an adjacency of their previous ranks. -/
theorem cancel_triples (H : IU4102.ZF M.obj) {x x' y y' : M.obj}
    (xf : TripleSucc x x') (yf : TripleSucc y y') (edge : IU4102.succ x' y') :
    IU4102.succ x y := by
  obtain ⟨a,b,xa,ab,bx⟩ := xf
  obtain ⟨c,d,yc,cd,dy⟩ := yf
  have e := IU4103.predEq H edge dy
  subst d
  have e := IU4103.predEq H bx cd
  subst c
  have e := IU4103.predEq H ab yc
  subst y
  exact xa

/-- No one-step adjacency anywhere in two three-spaced runs, even
    with different bases and independently nonstandard internal lengths. -/
theorem painted_runs_no_incidence (H : IU4102.ZF M.obj) {b c t u f g : M.obj}
    (fb : IU4102.void b ∨ IU4102.lim b) (gc : IU4102.void c ∨ IU4102.lim c)
    (rf : TripleRun M.omega t (0 : N M).v b f) (rg : TripleRun M.omega u (0 : N M).v c g) :
    ∀ n m : N M, ¬ IU4102.succ (read M f n.v) (read M g m.v) := by
  let F (n : N M) := ∀ m : N M, ¬ IU4102.succ (read M f n.v) (read M g m.v)
  have dc : IU823FO.D (base M) (fun x => F (asN M x)) := by
    let n := (Num.norm (V.root M)).up
    let m := Num.norm (V.last (base M))
    exact IU823FO.D.allN (r:=fun x m => ¬ IU4102.succ (read M f (asN M x).v) (read M g m.v))
      ((succ_code ((V.const f).rd n.v) ((V.const g).rd m.v)).neg)
  intro n
  apply IU823FO.D.ind (r:=F) dc _ _ n
  · intro m s
    rcases casesN m with z|⟨j,e⟩
    · rw [z,read_old rg.1 rg.2.1] at s
      exact base_has_no_predecessor gc s
    · rw [e,read_old rf.1 rf.2.1] at s
      obtain ⟨x,y,_,xy,yt⟩ := run_step rg j
      have eq := IU4103.predEq H s yt
      exact base_has_no_predecessor fb (eq.symm ▸ xy)
  · intro i ih m s
    rcases casesN m with z|⟨j,e⟩
    · rw [z,read_old rg.1 rg.2.1] at s
      exact base_has_no_predecessor gc s
    · rw [e] at s
      exact ih j (cancel_triples H (run_step rf i) (run_step rg j) s)

theorem triple_ranks_not_adjacent (H : IU4102.ZF M.obj) {a z x y : M.obj}
    (zz : IU4102.void z) (tx : TripleRank M.omega a z x) (ty : TripleRank M.omega a z y) :
    ¬ IU4102.succ x y := by
  have ez : z = (0 : N M).v := M.ext _ _ (fun q =>
    ⟨fun h => (zz q h).elim,fun h => (M.empty_spec q h).elim⟩)
  subst z
  obtain ⟨t,b,f,n,_,_,fb,nw,_,rf,vf⟩ := tx
  obtain ⟨u,c,g,m,_,_,gc,mw,_,rg,vg⟩ := ty
  let i : N M := ⟨n,nw⟩
  let j : N M := ⟨m,mw⟩
  simpa only [i,j,read_old rf.1 vf,read_old rg.1 vg] using painted_runs_no_incidence H fb gc rf rg i j

/-- Exact two-path nonincidence for the original allocated ladders,
    at arbitrary ordinal ranks and internal depths. -/
theorem allocated_slots_no_incidence {P : RawPlan M} {L W z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r s : N M} (ar : active P r) (as' : active P s)
    (lr : IU4102.lim (rank P.I r)) (ls : IU4102.lim (rank P.I s))
    {p q : M.obj} (gp : IU4103.maps p M.omega M.omega) (gq : IU4103.maps q M.omega M.omega) (n m : N M) :
    ¬ IU4102.succ (rank P.I (lo (slot P L W r p n))) (rank P.I (lo (slot P L W s q m))) := by
  obtain ⟨_,_,rl,_,_,_⟩ := slot_locates trees ar lr gp n
  obtain ⟨_,_,sl,_,_,_⟩ := slot_locates trees as' ls gq m
  exact triple_ranks_not_adjacent P.H zz (allocated _ _ _ rl) (allocated _ _ _ sl)

end IU4101RungSpacing
