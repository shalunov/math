import IU4101SafeRungCutoff

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload
open IU4101LimitMarkerDigits IU4101LimitLocation IU4101LookupBank IU4101SafeRungCutoff IU4102.Native Classical
noncomputable section
namespace IU4101PathCutoff
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 65000000
set_option maxRecDepth 16000

/-- Realized rather than postulated separation of distinct full paths.
A path is the actual model graph on omega; it is not a typed set of
external finite approximations. -/
theorem paths_split {f g : M.obj} (hf : IU311Internal.On M M.omega f)
    (hg : IU311Internal.On M M.omega g) (neq : f ≠ g) :
    ∃ j : N M, read M f j.v ≠ read M g j.v := by
  apply Classical.byContradiction
  intro no
  apply neq
  apply IU311Internal.On.ext hf hg
  intro j h
  exact Classical.byContradiction (fun ne => no ⟨⟨j,h⟩,ne⟩)

def firstDifferent (f g : M.obj) : N M :=
  pick 0 (TraceP.Least (fun j : N M => read M f j.v ≠ read M g j.v))

theorem first_different_code {f g : Γ → M.obj} (df : V A f) (dg : V A g) :
    Num A (fun x => firstDifferent (f x) (g x)) := by
  unfold firstDifferent TraceP.Least
  apply Num.pick
  let j := Num.norm (V.last A)
  apply IU823FO.D.and (((df.up.rd j.v).eq (dg.up.rd j.v)).neg)
  apply IU823FO.D.allN
  let i := Num.norm (V.last A.up)
  exact (i.lt j.up).imp (((df.up.up.rd i.v).eq (dg.up.up.rd i.v)).neg.neg)

theorem first_different_exact {f g : M.obj} (hf : IU311Internal.On M M.omega f)
    (hg : IU311Internal.On M M.omega g) (neq : f ≠ g) :
    read M f (firstDifferent f g).v ≠ read M g (firstDifferent f g).v := by
  let j := Num.norm (V.root M)
  obtain ⟨i,hi⟩ := TraceP.least_exists
    ((((V.const f).rd j.v).eq ((V.const g).rd j.v)).neg) (paths_split hf hg neq)
  have e : firstDifferent f g = i :=
    pick_spec hi (fun _ h => anti (TraceP.Least.le h hi.1) (TraceP.Least.le hi h.1))
  exact e.symm ▸ hi.1

def innerBound (w : M.obj) (n : N M) (i : N M) :=
  stack (fun j : N M => firstDifferent (read M w i.v) (read M w j.v)) n

theorem inner_bound_code {w : Γ → M.obj} (dw : V A w) {n i : Γ → N M}
    (dn : Num A n) (di : Num A i) : Num A (fun x => innerBound (w x) (n x) (i x)) := by
  let g := dn.tab (show FnV A (fun x j => firstDifferent (read M (w x) (i x).v) (read M (w x) j.v)) from
    first_different_code (dw.up.rd di.up.v) (dw.up.rd (Num.norm (V.last A)).v))
  simpa only [tab,hi_cp,innerBound] using g.hi

/-- This nested finite fold does not extract an exterior finite list.
It takes the cutoff for every pair in the same in-model path roster. -/
def pathCutoff (w : M.obj) (n old : N M) :=
  S (plus old (stack (innerBound w n) n))

theorem path_cutoff_code {w : Γ → M.obj} (dw : V A w) {n old : Γ → N M}
    (dn : Num A n) (dold : Num A old) :
    Num A (fun x => pathCutoff (w x) (n x) (old x)) := by
  let g := dn.tab (show FnV A (fun x j => innerBound (w x) (n x) j) from
    inner_bound_code dw.up dn.up (Num.norm (V.last A)))
  simpa only [tab,hi_cp,pathCutoff] using (dold.add g.hi).s

theorem path_cutoff_lt (w : M.obj) (n old : N M) {i j : N M} (hi : i < n) (hj : j < n) :
    firstDifferent (read M w i.v) (read M w j.v) < pathCutoff w n old := by
  let q := Num.norm (V.root M)
  have a : Inside (fun j : N M => firstDifferent (read M w i.v) (read M w j.v)) :=
    graph_exists (first_different_code (V.const (read M w i.v)) ((V.const w).rd q.v))
  have b : Inside (innerBound w n) := graph_exists (inner_bound_code (V.const w) (Num.const n) q)
  exact ltS.mpr (ll (ll (stack_traces_bound a hj) (stack_traces_bound b hi)) (leQ old _))

theorem reached_after_depth {w : M.obj} {n old : N M}
    (paths : ∀ i : N M, i < n → IU311Internal.On M M.omega (read M w i.v)) :
    old < pathCutoff w n old ∧
      ∀ i j : N M, i < n → j < n → read M w i.v ≠ read M w j.v →
        ∃ k : N M, k < pathCutoff w n old ∧
          read M (read M w i.v) k.v ≠ read M (read M w j.v) k.v := by
  refine ⟨ltS.mpr (leP _ _),fun i j hi hj diff => ?_⟩
  exact ⟨_,path_cutoff_lt w n old hi hj,first_different_exact (paths i hi) (paths j hj) diff⟩

/-- One actual shared old-path freezing depth. Both physical sides
can be fed in succession through the same monotone precedence; the
two independent guarantees here are rank avoidance and path split. -/
theorem freeze_cutoff_on_ladder {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (roster old : N M)
    (act : ∀ i : N M, i < lo roster → active P (look roster i))
    (paths : M.obj) (n : N M)
    (typed : ∀ i : N M, i < n → IU311Internal.On M M.omega (read M paths i.v)) :
    ∃ k : N M, old < k ∧
      (∀ i j : N M, i < lo roster → k ≤ j →
        Safe (rank P.I (look roster i)) (rank P.I (rungIndex P L r j))) ∧
      (∀ i j : N M, i < n → j < n → read M paths i.v ≠ read M paths j.v →
        ∃ t : N M, t < k ∧ read M (read M paths i.v) t.v ≠ read M (read M paths j.v) t.v) := by
  obtain ⟨o,s⟩ := safe_cutoff_exists ha lad diagram ar lr roster old act
  let init := safeCutoff P L r roster old
  let k := pathCutoff paths n init
  obtain ⟨dep,split⟩ := reached_after_depth (old:=init) typed
  exact ⟨k,llt o dep,fun i j hi kj => s i j hi (ll (.inr dep) kj),split⟩

end IU4101PathCutoff
