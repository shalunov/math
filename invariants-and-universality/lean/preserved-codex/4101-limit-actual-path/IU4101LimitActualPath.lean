import IU4101OrdinalRecordRoster
import IU4101FrozenAncestors
import IU4102UnfoldedRootSignals

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101LimitLocation IU4101LimitMarkerDigits
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101RawPayload
open IU4101PhysicalFreeze IU4101SingleTreeDock IU4101FrozenAncestors IU4102.Native Classical
noncomputable section
namespace IU4101LimitActualPath
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def AtPredecessor (P : RawPlan M) (q s : N M) :=
  active P s ∧ IU4102.succ (rank P.I s) (rank P.I q)

def beforeRank (P : RawPlan M) (q : N M) :=
  pick 0 (AtPredecessor P q)

theorem before_rank_code (P : RawPlan M) {q : Γ → N M} (dq : Num A q) :
    Num A (fun x => beforeRank P (q x)) := by
  unfold beforeRank AtPredecessor
  apply Num.pick
  let s := Num.norm (V.last A)
  exact (active_code P s).and (succ_code (rank_code (V.const P.I) s)
    (rank_code (V.const P.I) dq.up))

theorem rung_predecessor {P : RawPlan M} {L W z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (j : N M) :
    AtPredecessor P (rungIndex P L r j) (beforeRank P (rungIndex P L r j)) := by
  let u := rank P.I r
  have ua := active_mem ar
  obtain ⟨k,hk⟩ := (trees.spaced.omegaSlots u ua lr j.v).mpr j.ok
  have ka := trees.height.1 _ ua _ (ladderRankBelow trees.ladders hk)
  obtain ⟨i,ik⟩ := IU4103.total P.index ka
  let q : N M := ⟨i,(IU4103.typed P.index ik).2⟩
  have wi : rungIndex P L r j = q := by
    unfold rungIndex
    rw [rung_read trees.ladders hk]
    exact rank_index_read ik
  have qk := (active_read (P:=P) (r:=q) ik).1
  obtain ⟨b,bk⟩ := tripleRankIsSucc P.H P.hw zz (allocated _ _ _ hk)
  have ba := trees.height.1 _ ka _ (IU4103.succMem bk)
  obtain ⟨s,rs,sa⟩ := index_at P ba
  have ps : AtPredecessor P q s := ⟨sa,by rw [rs,qk]; exact bk⟩
  have unique (t : N M) (pt : AtPredecessor P q t) : t = s := by
    have e := IU4103.predEq P.H pt.2 ps.2
    exact N.ext (IU4103.unique P.index pt.1 (e.symm ▸ ps.1))
  rw [wi]
  have e : beforeRank P q = s := by
    unfold beforeRank
    exact pick_spec ps unique
  rw [e]
  exact ps

def digitNamed (P : RawPlan M) (B C E D x : M.obj) (s q : N M) :=
  pick 0 (fun k => rankedRecord P B C E D s q k = x)

theorem digit_named_code (P : RawPlan M) (B C E : M.obj) {D x : Γ → M.obj} {s q : Γ → N M}
    (d : V A D) (dx : V A x) (ds : Num A s) (dq : Num A q) :
    Num A (fun t => digitNamed P B C E (D t) (x t) (s t) (q t)) := by
  unfold digitNamed
  apply Num.pick
  exact (ranked_record_code P B C E d.up ds.up dq.up (Num.norm (V.last A))).eq dx.up

theorem digit_named_read {P : RawPlan M} {B C E D x : M.obj} {s q : N M}
    (hx : LogicalRecord P B C E D s q x) :
    rankedRecord P B C E D s q (digitNamed P B C E D x s q) = x := by
  obtain ⟨i,ix⟩ := ranked_record_onto hx
  have d : digitNamed P B C E D x s q = i := by
    unfold digitNamed
    exact pick_spec (p:=fun j => rankedRecord P B C E D s q j = x) ix
      (fun _ h => ranked_record_inj (h.trans ix.symm))
  rwa [d]

def oldDigit (old : M.obj) (j : N M) := asN M (read M old j.v)

def tailDigit (P : RawPlan M) (L B C E D f : M.obj) (r j : N M) :=
  let q := rungIndex P L r j
  digitNamed P B C E D (read M f j.v) (beforeRank P q) q

def physicalDigit (P : RawPlan M) (L B C E D f old : M.obj) (r k j : N M) :=
  if j < k then oldDigit old j else tailDigit P L B C E D f r j

theorem physical_digit_code (P : RawPlan M) (L B C E : M.obj) {D f old : Γ → M.obj}
    {r k j : Γ → N M} (d : V A D) (df : V A f) (dOld : V A old)
    (dr : Num A r) (dk : Num A k) (dj : Num A j) :
    Num A (fun t => physicalDigit P L B C E (D t) (f t) (old t) (r t) (k t) (j t)) := by
  let q := rung_index_code P L dr dj
  exact Num.cond (dj.lt dk) (Num.norm (dOld.rd dj.v))
    (digit_named_code P B C E d (df.rd dj.v) (before_rank_code P q) q)

def physicalPath (P : RawPlan M) (L B C E D f old : M.obj) (r k : N M) :=
  graphSet M.omega (fun j => (physicalDigit P L B C E D f old r k (asN M j)).v)

theorem physical_path_code (P : RawPlan M) (L B C E : M.obj) {D f old : Γ → M.obj}
    {r k : Γ → N M} (d : V A D) (df : V A f) (dOld : V A old)
    (dr : Num A r) (dk : Num A k) :
    V A (fun t => physicalPath P L B C E (D t) (f t) (old t) (r t) (k t)) :=
  graphSet_code (V.const _) (physical_digit_code P L B C E d.up df.up dOld.up dr.up dk.up
    (Num.norm (V.last A))).v

theorem physical_path_read (P : RawPlan M) (L B C E D f old : M.obj) (r k : N M) :
    IU4103.maps (physicalPath P L B C E D f old r k) M.omega M.omega ∧
    ∀ j : N M, read M (physicalPath P L B C E D f old r k) j.v =
      (physicalDigit P L B C E D f old r k j).v := by
  obtain ⟨gp,ev⟩ := built_graph M.omega (P:=IU4102.el M.omega)
    ((physical_digit_code P L B C E (V.const D) (V.const f) (V.const old)
      (Num.const r) (Num.const k) (Num.norm (V.root M))).v)
    (fun j _ => (physicalDigit P L B C E D f old r k (asN M j)).ok)
  refine ⟨gp,fun j => read_old gp ((ev j.v _).mpr ⟨j.ok,?_⟩)⟩
  rw [asN_v j]

/-- Real physical old-model omega path, with every original
past digit unchanged. Every slot has the original ancestor and
the indexed child reads the actual target record, not a raw
integer that only denotes a possibly duplicated occurrence. -/
theorem actual_path_from_line {P : RawPlan M} {L W B C E D f old z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (k : N M) (go : IU4103.maps old M.omega M.omega)
    (typed : ∀ j : N M, k ≤ j → let q := rungIndex P L r j
      LogicalRecord P B C E D (beforeRank P q) q (read M f j.v))
    (oldAgrees : ∀ j : N M, j < k → let q := rungIndex P L r j
      rankedRecord P B C E D (beforeRank P q) q (oldDigit old j) = read M f j.v) :
    let v := physicalPath P L B C E D f old r k
    IU4103.maps v M.omega M.omega ∧
    (∀ j : N M, j < k → read M v j.v = read M old j.v) ∧
    (∀ j : N M, let q := rungIndex P L r j
      AtPredecessor P q (beforeRank P q) ∧
      rankedRecord P B C E D (beforeRank P q) q (asN M (read M v j.v)) = read M f j.v) ∧
    ∀ j : N M, Parent P.a L W P.I (slot P L W r v (S j)) (slot P L W r v j) := by
  obtain ⟨gp,pd⟩ := physical_path_read P L B C E D f old r k
  refine ⟨gp,?_,?_,fun j => slot_parent trees ar lr gp j (original_succ j)⟩
  · intro j hj
    rw [pd,physicalDigit,ite_eq_left hj]
    let a : N M := ⟨read M old j.v,(IU4103.typed go (legal_read_old go j.ok)).2⟩
    exact congrArg N.v (asN_v a)
  · intro j
    refine ⟨rung_predecessor trees zz allocated ar lr j,?_⟩
    rw [pd,asN_v,physicalDigit]
    by_cases hj : j < k
    · rw [ite_eq_left hj]
      exact oldAgrees j hj
    · rw [ite_eq_right hj]
      exact digit_named_read (typed j ((IU823FO.total k j).resolve_right hj))


open IU4101LimitEndpointPlacement IU4101LimitFreeBranch IU4101OrdinalWords
open IU4101ActualSuccessorNOR IU4101UpperFieldRoster IU4101RankLabelledDemands
open IU4101UpperSemanticPlacement IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin
open IU4101RenderedRestrictionWords IU4101PhysicalCandidate

/-- Arbitrary original limit endpoint: refine an exact physical
tree prefix, realize the prescribed next-rank neighbor bits, and
obtain a genuine branch whose digits read the same actual logical
record line at all rungs. At old depths the compatible packet
roster is read from the already fixed original child indices. -/
theorem actual_physical_limit_vertex
    {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D z old : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (trees : AddressTrees M.omega P.a L W) (tw : IU4102.tower M.omega P.a L C E Q)
    (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a) (dx : M.mem D P.X)
    (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r t : N M} (ra : active P r) (ta : active P t)
    (lr : IU4102.lim (rank P.I r)) (rt : IU4102.succ (rank P.I r) (rank P.I t))
    (pZ : IU4102.val T (rank P.I t) (plane P T t))
    {table : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    (packets upper bits part bound : N M) (go : IU4103.maps old M.omega M.omega)
    (oldKeys : ∀ i : N M, i < lo packets → Distinct P B C E D (sRank (look packets i)) (triples (look packets i)))
    (oldRanks : ∀ i : N M, i < lo packets → rRank (look packets i) = rungIndex P L r i)
    (oldAgrees : ∀ j : N M, j < lo packets → let q := rungIndex P L r j
      rankedRecord P B C E D (beforeRank P q) q (oldDigit old j) = realize P B C E D (look packets j))
    (us : ∀ i : N M, i < lo upper → sRank (look upper i) = r)
    (ut : ∀ i : N M, i < lo upper → rRank (look upper i) = t)
    (ud : ∀ i j : N M, i < lo upper → j < lo upper → i ≠ j →
      ¬ SemanticRecord P B C E D (look upper i) (look upper j)) :
    let free := completeTestWord P T B C E D r t upper
    let U := endpointWord P L r packets free
    let pref := oldPrefixGraph P B C E D packets
    ∃ m : N M, ∃ v : M.obj, lo m = part ∧ bound < m ∧
      IU4103.maps v M.omega M.omega ∧
      (∀ j : N M, j < lo packets → read M v j.v = read M old j.v) ∧
      (∀ j : N M, let q := rungIndex P L r j
        rankedRecord P B C E D (beforeRank P q) q (asN M (read M v j.v)) =
          read M (extendLine P L W B C E D r (lo packets) m (lo free) pref (wordAt P B C E D r free)) j.v) ∧
      (∀ j : N M, Parent P.a L W P.I (slot P L W r v (S j)) (slot P L W r v j)) ∧
      ∀ i : N M, i < lo upper →
        bit table (edgeWord t (cp m (endpointLabelBody packets free))
          (restriction P T B C E D (withTests (look upper i) U))) = IU823FO.bool (look bits i) := by
  dsimp only
  let free := completeTestWord P T B C E D r t upper
  let pref := oldPrefixGraph P B C E D packets
  let word := wordAt P B C E D r free
  obtain ⟨m,hp,hb,_,_,_,before,edges⟩ := actual_limit_occurrence diagram tw lad ha dx ra ta lr rt pZ
    lookup packets upper bits part bound oldKeys oldRanks us ut ud
  let f := extendLine P L W B C E D r (lo packets) m (lo free) pref word
  let v := physicalPath P L B C E D f old r (lo packets)
  have typed (j : N M) (h : lo packets ≤ j) :
      LogicalRecord P B C E D (beforeRank P (rungIndex P L r j)) (rungIndex P L r j) (read M f j.v) := by
    have no : ¬ j < lo packets := nlt h
    rw [(extend_line_spec P L W B C E D r (lo packets) m (lo free) pref word).2 j,line,ite_eq_right no]
    exact fresh_record_valid P L W B C E D r (lo packets) m (lo free) word j (beforeRank P (rungIndex P L r j))
  have oldF (j : N M) (h : j < lo packets) :
      rankedRecord P B C E D (beforeRank P (rungIndex P L r j)) (rungIndex P L r j) (oldDigit old j) =
        read M f j.v := (oldAgrees j h).trans (before j h).symm
  obtain ⟨gp,past,records,parents⟩ := actual_path_from_line trees zz allocated ra lr (lo packets) go typed oldF
  exact ⟨m,v,hp,hb,gp,past,fun j => (records j).2,parents,edges⟩

end IU4101LimitActualPath
