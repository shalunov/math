import IU4101TemporaryCoreGuard
import IU4101LimitActualPath

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawCoordinates IU4101ActualRankQueries IU4101RawPayload IU4101OrdinalAlphabet IU4101LimitActualPath
open IU4101FirstSuccessorRestriction IU4101RankLabelledDemands IU4101PhysicalLookupJoin IU4101PhysicalRecordRestriction
open IU4102.Native Classical
noncomputable section
namespace IU4101PhysicalEdgeRows
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

/-- Numeric label and actual ordered alphabet word of the old
endpoint, read from its single designated physical roster. -/
def entry (F i : M.obj) (k : N M) := asN M (read M (read M F i) k.v)

theorem entry_code {F i : Γ → M.obj} {k : Γ → N M}
    (dF : V A F) (di : V A i) (dk : Num A k) :
    Num A (fun t => entry (F t) (i t) (k t)) :=
  Num.norm ((dF.rd di).rd dk.v)

def edgeAt (P : RawPlan M) (T B C E D Packets Words : M.obj) (tab : Real M)
    (s r j k : N M) :=
  let lower := entry Words (rank P.I s) j
  let upper := entry Packets (rank P.I r) k
  bit tab (edgeWord r (lo lower) (restriction P T B C E D (withTests upper (hi lower)))) = 1

theorem edge_at_code (P : RawPlan M) (T B C E : M.obj)
    {D Packets Words : Γ → M.obj} {tab : Γ → Real M} {s r j k : Γ → N M}
    (dD : V A D) (dP : V A Packets) (dW : V A Words) (dt : RV A tab)
    (ds : Num A s) (dr : Num A r) (dj : Num A j) (dk : Num A k) :
    IU823FO.D A (fun t => edgeAt P T B C E (D t) (Packets t) (Words t) (tab t) (s t) (r t) (j t) (k t)) := by
  let lower := entry_code dW (rank_code (V.const P.I) ds) dj
  let upper := entry_code dP (rank_code (V.const P.I) dr) dk
  let rest := restriction_code P T B C E dD (with_tests_code upper lower.hi)
  have e : Num A (fun t => edgeWord (r t) (lo (entry (Words t) (rank P.I (s t)) (j t)))
      (restriction P T B C E (D t) (withTests (entry (Packets t) (rank P.I (r t)) (k t))
        (hi (entry (Words t) (rank P.I (s t)) (j t)))))) := by
    exact field_word_code dr lower.lo.lo lower.lo.hi rest.lo rest.hi
  exact (dt.bit.call e).eq (Num.const 1)

def successorMask (P : RawPlan M) (T B C E D Packets Words : M.obj) (tab : Real M)
    (s r k : N M) :=
  IU311Internal.cut M M.omega (fun j => edgeAt P T B C E D Packets Words tab s r (asN M j) k)

theorem successor_mask_code (P : RawPlan M) (T B C E : M.obj)
    {D Packets Words : Γ → M.obj} {tab : Γ → Real M} {s r k : Γ → N M}
    (dD : V A D) (dP : V A Packets) (dW : V A Words) (dt : RV A tab)
    (ds : Num A s) (dr : Num A r) (dk : Num A k) :
    V A (fun t => successorMask P T B C E (D t) (Packets t) (Words t) (tab t) (s t) (r t) (k t)) :=
  IU311Internal.vCut (V.const _) (edge_at_code P T B C E dD.up dP.up dW.up dt.up
    ds.up dr.up (Num.norm (V.last A)) dk.up)

theorem successor_mask_exact (P : RawPlan M) (T B C E D Packets Words : M.obj)
    (tab : Real M) (s r k : N M) :
    M.sub (successorMask P T B C E D Packets Words tab s r k) M.omega ∧
    ∀ j : N M, M.mem j.v (successorMask P T B C E D Packets Words tab s r k) ↔
      edgeAt P T B C E D Packets Words tab s r j k := by
  have e (j : M.obj) := IU311Internal.mem_cut M.omega
    (edge_at_code P T B C E (V.const D) (V.const Packets) (V.const Words) (RV.const tab)
      (Num.const s) (Num.const r) (Num.norm (V.root M)) (Num.const k)) j
  refine ⟨fun j h => ((e j).mp h).1,fun j => ?_⟩
  have p := e j.v
  rwa [asN_v,and_iff_right j.ok] at p

def successorRow (P : RawPlan M) (T B C E D Packets Words : M.obj)
    (table : Real M) (s r : N M) :=
  graphSet M.omega (fun k => successorMask P T B C E D Packets Words table s r (asN M k))

theorem successor_row_code (P : RawPlan M) (T B C E : M.obj)
    {D Packets Words : Γ → M.obj} {table : Γ → Real M} {s r : Γ → N M}
    (dD : V A D) (dP : V A Packets) (dW : V A Words) (dt : RV A table)
    (ds : Num A s) (dr : Num A r) :
    V A (fun t => successorRow P T B C E (D t) (Packets t) (Words t) (table t) (s t) (r t)) :=
  graphSet_code (V.const _) (successor_mask_code P T B C E dD.up dP.up dW.up dt.up
    ds.up dr.up (Num.norm (V.last A)))

/-- Literal raw old-model successor row built from all physical
packet and lower-word reads, using exactly one original lookup
table and original restriction. This does not infer the packet and
word families from the target row. -/
theorem successor_row_exact (P : RawPlan M) (T B C E D Packets Words : M.obj)
    (table : Real M) (s r : N M) :
    let f := successorRow P T B C E D Packets Words table s r
    IU4102.graph f (IU4102.el M.omega) (fun U => M.sub U M.omega) ∧
    ∀ j k : N M, M.mem j.v (read M f k.v) ↔ edgeAt P T B C E D Packets Words table s r j k := by
  obtain ⟨g,e⟩ := built_graph M.omega (P:=fun U => M.sub U M.omega)
    (successor_mask_code P T B C E (V.const D) (V.const Packets) (V.const Words) (RV.const table)
      (Num.const s) (Num.const r) (Num.norm (V.root M))) (fun k _ =>
    (successor_mask_exact P T B C E D Packets Words table s r (asN M k)).1)
  refine ⟨g,fun j k => ?_⟩
  have e' := read_old g ((e k.v _).mpr ⟨k.ok,rfl⟩)
  rw [successorRow,e',asN_v]
  exact (successor_mask_exact P T B C E D Packets Words table s r k).2 j


structure Endpoints (P : RawPlan M) (Base Paths : M.obj) : Prop where
  baseFam : IU4102.graph Base (fun i => M.mem i P.a ∧ IU4102.void i)
    (fun f => IU4102.graph f (IU4102.el M.omega) (fun x => IU4102.graph x (IU4102.el M.omega) IU4102.Native.Bits))
  pathFam : IU4102.graph Paths (fun i => M.mem i P.a ∧ IU4102.lim i)
    (fun f => IU4102.graph f (IU4102.el M.omega) (fun p => IU4103.maps p M.omega M.omega))

def anyPred (i : M.obj) := ∃ j, IU4102.succ j i

theorem any_pred_code {i : Γ → M.obj} (d : V A i) :
    IU823FO.D A (fun t => anyPred (i t)) :=
  IU823FO.D.ex (succ_code (V.last A) d.up)

def rawRank (P : RawPlan M) (T B C E D Packets Words Base Paths : M.obj)
    (table : Real M) (i : M.obj) :=
  if anyPred i then
    let r := rankIndex P i
    successorRow P T B C E D Packets Words table (beforeRank P r) r
  else if IU4102.void i then read M Base i else read M Paths i

theorem raw_rank_code (P : RawPlan M) (T B C E : M.obj)
    {D Packets Words Base Paths : Γ → M.obj} {table : Γ → Real M} {i : Γ → M.obj}
    (dD : V A D) (dP : V A Packets) (dW : V A Words) (dB : V A Base) (dL : V A Paths)
    (dt : RV A table) (di : V A i) :
    V A (fun t => rawRank P T B C E (D t) (Packets t) (Words t) (Base t) (Paths t) (table t) (i t)) := by
  let r := rank_index_code P di
  unfold rawRank
  exact V.ite (any_pred_code di) (successor_row_code P T B C E dD dP dW dt (before_rank_code P r) r)
    (V.ite (zero_code di) (dB.rd di) (dL.rd di))

def rawGenerated (P : RawPlan M) (T B C E D Packets Words Base Paths : M.obj)
    (table : Real M) :=
  graphSet P.a (rawRank P T B C E D Packets Words Base Paths table)

theorem rank_index_actual {P : RawPlan M} {i : M.obj} (ia : M.mem i P.a) :
    rank P.I (rankIndex P i) = i ∧ active P (rankIndex P i) := by
  obtain ⟨v,hv⟩ := IU4103.total P.index ia
  let j : N M := ⟨v,(IU4103.typed P.index hv).2⟩
  have r := rank_index_read (P:=P) (r:=j) hv
  rw [r]
  exact active_read hv

theorem before_rank_actual {P : RawPlan M} {r : N M} (ar : active P r)
    (ha : IU4102.ord P.a) {i : M.obj} (pred : IU4102.succ i (rank P.I r)) :
    rank P.I (beforeRank P r) = i ∧ active P (beforeRank P r) := by
  have ia := ha.1 _ (active_mem ar) _ (IU4103.succMem pred)
  obtain ⟨j,eq,aj⟩ := index_at P ia
  have e : AtPredecessor P r j := ⟨aj,eq.symm ▸ pred⟩
  have unique (v : N M) (p : AtPredecessor P r v) : v = j := by
    have en := IU4103.predEq P.H p.2 e.2
    exact N.ext (IU4103.unique P.index p.1 (en.symm ▸ aj))
  have done : beforeRank P r = j := by unfold beforeRank; exact pick_spec e unique
  rw [done]
  exact ⟨eq,aj⟩

/-- Real nominal raw diagram for the marked finite record families:
every successor payload is synthesized from the physical label and
word rosters by the unchanged table; the two separately typed
endpoint families are retained without any reencoding or rank
replacement. This does not itself produce the globally coherent
endpoint and packet rosters. -/
theorem actual_generated_raw {P : RawPlan M} (T B C E D Packets Words Base Paths : M.obj)
    (table : Real M) (endpoints : Endpoints P Base Paths) :
    let X := rawGenerated P T B C E D Packets Words Base Paths table
    M.mem X P.X ∧
    (∀ i, M.mem i P.a → IU4102.void i → read M X i = read M Base i) ∧
    (∀ i, M.mem i P.a → IU4102.lim i → read M X i = read M Paths i) ∧
    ∀ i, M.mem i P.a → anyPred i → ∀ j k : N M,
      M.mem j.v (read M (read M X i) k.v) ↔
        edgeAt P T B C E D Packets Words table (beforeRank P (rankIndex P i)) (rankIndex P i) j k := by
  obtain ⟨g,eq⟩ := built_graph P.a (P:=fun _ => True)
    (raw_rank_code P T B C E (V.const D) (V.const Packets) (V.const Words) (V.const Base) (V.const Paths)
      (RV.const table) (V.root M)) (fun _ _ => trivial)
  let X := rawGenerated P T B C E D Packets Words Base Paths table
  have rawRead (i : M.obj) (ia : M.mem i P.a) :
      read M X i = rawRank P T B C E D Packets Words Base Paths table i :=
    read_old g ((eq _ _).mpr ⟨ia,rfl⟩)
  have zb (i : M.obj) (ia : M.mem i P.a) (iz : IU4102.void i) : read M X i = read M Base i := by
    rw [rawRead i ia,rawRank,ite_eq_right (fun ⟨j,h⟩ => iz _ (IU4103.succMem h)),ite_eq_left iz]
  have lim (i : M.obj) (ia : M.mem i P.a) (il : IU4102.lim i) : read M X i = read M Paths i := by
    have no : ¬ anyPred i := il.2
    rw [rawRead i ia,rawRank,ite_eq_right no,ite_eq_right il.1]
  have succ (i : M.obj) (ia : M.mem i P.a) (ip : anyPred i) :
      read M X i = successorRow P T B C E D Packets Words table (beforeRank P (rankIndex P i)) (rankIndex P i) := by
    rw [rawRead i ia,rawRank,ite_eq_left ip]
  have raw : RawAddressData M.omega P.a X := by
    refine ⟨g,?_,?_,?_⟩
    · intro i f iv iz
      have ia := (IU4103.typed g iv).1
      have e := (read_old g iv).symm.trans (zb i ia iz)
      exact e.symm ▸ (IU4103.typed endpoints.baseFam (legal_read_old endpoints.baseFam ⟨ia,iz⟩)).2
    · intro i j f iv h
      have ia := (IU4103.typed g iv).1
      have e := (read_old g iv).symm.trans (succ i ia ⟨j,h⟩)
      exact e.symm ▸ (successor_row_exact P T B C E D Packets Words table
        (beforeRank P (rankIndex P i)) (rankIndex P i)).1
    · intro i f iv il
      have ia := (IU4103.typed g iv).1
      have e := (read_old g iv).symm.trans (lim i ia il)
      exact e.symm ▸ (IU4103.typed endpoints.pathFam (legal_read_old endpoints.pathFam ⟨ia,il⟩)).2
  refine ⟨(P.raw X).mpr raw,zb,lim,fun i ia ip j k => ?_⟩
  rw [succ i ia ip]
  exact (successor_row_exact P T B C E D Packets Words table _ _).2 j k

end IU4101PhysicalEdgeRows
