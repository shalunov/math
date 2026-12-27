import IU4101PhysicalEdgeRows
import IU4101ActualAddressDepth

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101LimitLocation IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101LimitMarkerDigits IU4101LimitActualPath
open IU4101OrdinalRecordRoster IU4101SuccessorRecords IU4101PhysicalCandidate IU4101RawPayload
open IU4101PhysicalLabelWord IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords
open IU4101RecordKeyFilter IU4101ActualAddressDepth IU4101PhysicalConeAction IU4101PhysicalEdgeRows IU4102.Native Classical
noncomputable section
namespace IU4101PhysicalPacketRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def localRecordCode (P : RawPlan M) (B C E D : M.obj) (s r j : N M) :=
  IU4101InternalEnumeration.enum (firstIndices P B C E D s r) j

theorem local_record_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {s r j : Γ → N M}
    (d : V A D) (ds : Num A s) (dr : Num A r) (dj : Num A j) :
    Num A (fun t => localRecordCode P B C E (D t) (s t) (r t) (j t)) :=
  IU4101InternalEnumeration.enum_code (first_indices_code P B C E d ds dr) dj

def noParent (M : Model.{u}) := cp (0 : N M) 0

def parentFrom (P : RawPlan M) (p : N M) :=
  cp 1 (cp (physicalLabel p) (cp (rRank p) (physicalWord P p)))

theorem parent_from_code (P : RawPlan M) {p : Γ → N M} (dp : Num A p) :
    Num A (fun t => parentFrom P (p t)) :=
  (Num.const 1).cp ((label_code dp).cp (dp.hi.lo.cp (word_code P dp)))

def packet (s r par rec : N M) :=
  cp s (cp r (cp (emptyNum M) (cp par rec)))

theorem packet_code {s r par rec : Γ → N M}
    (ds : Num A s) (dr : Num A r) (dp : Num A par) (dc : Num A rec) :
    Num A (fun t => packet (s t) (r t) (par t) (rec t)) :=
  ds.cp (dr.cp ((Num.const _).cp (dp.cp dc)))

def packetAt (P : RawPlan M) (B C E D : M.obj) (r j par : N M) :=
  packet (beforeRank P r) r par (localRecordCode P B C E D (beforeRank P r) r j)

theorem packet_at_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {r j par : Γ → N M}
    (dD : V A D) (dr : Num A r) (dj : Num A j) (dp : Num A par) :
    Num A (fun t => packetAt P B C E (D t) (r t) (j t) (par t)) :=
  packet_code (before_rank_code P dr) dr dp (local_record_code P B C E dD (before_rank_code P dr) dr dj)

theorem packet_at_fields (P : RawPlan M) (B C E D : M.obj) (r j par : N M) :
    let q := packetAt P B C E D r j par
    sRank q = beforeRank P r ∧ rRank q = r ∧ parentPart q = par ∧
    realize P B C E D q = rankedRecord P B C E D (beforeRank P r) r j ∧
    Distinct P B C E D (beforeRank P r) (triples q) := by
  have mem := IU4101InternalEnumeration.enum_mem
    (first_indices_unbounded P B C E D (beforeRank P r) r) j
  have v := ((first_indices_read P B C E D (beforeRank P r) r _).mp mem).1
  simpa only [packetAt,packet,sRank,rRank,parentPart,recordPart,realize,rankedRecord,
    IU4101RenderedRestrictionWords.datum,lo_cp,hi_cp,triples,localRecordCode,Valid,true_and] using v

def alongStep (P : RawPlan M) (L B C E D p : M.obj) (u j last : N M) :=
  packetAt P B C E D (rungIndex P L u j) (asN M (read M p j.v))
    (if j = 0 then noParent M else parentFrom P last)

theorem along_step_code (P : RawPlan M) (L B C E : M.obj)
    {D p : Γ → M.obj} {u j last : Γ → N M} (dD : V A D) (dp : V A p)
    (du : Num A u) (dj : Num A j) (dlast : Num A last) :
    Num A (fun t => alongStep P L B C E (D t) (p t) (u t) (j t) (last t)) :=
  packet_at_code P B C E dD (rung_index_code P L du dj) (Num.norm (dp.rd dj.v))
    (Num.cond (dj.eq (Num.const 0)) (Num.const _) (parent_from_code P dlast))

def along (P : RawPlan M) (L B C E D p : M.obj) (u : N M) :=
  iter (0 : N M) (alongStep P L B C E D p u)

theorem along_code (P : RawPlan M) (L B C E : M.obj)
    {D p : Γ → M.obj} {u n : Γ → N M} (dD : V A D) (dp : V A p) (du : Num A u) (dn : Num A n) :
    Num A (fun t => along P L B C E (D t) (p t) (u t) (n t)) :=
  Num.iter (s:=fun t j z => alongStep P L B C E (D t) (p t) (u t) j z) (Num.const 0) dn
    (along_step_code P L B C E dD.up.up dp.up.up du.up.up
      (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem along_succ (P : RawPlan M) (L B C E D p : M.obj) (u j : N M) :
    along P L B C E D p u (S j) = alongStep P L B C E D p u j (along P L B C E D p u j) :=
  iter_succ _ (fun e f => along_step_code P L B C E (V.const D) (V.const p) (Num.const u) e f) j

/-- An actual finite original path prints a typed packet at its
terminal node. The label and ordered word of the actual preceding
packet, then its original rank, are retained in the parent fields. -/
theorem along_exact (P : RawPlan M) (L B C E D p : M.obj) (u j : N M) :
    let r := rungIndex P L u j
    let z := along P L B C E D p u (S j)
    sRank z = beforeRank P r ∧ rRank z = r ∧
    realize P B C E D z =
      rankedRecord P B C E D (beforeRank P r) r (asN M (read M p j.v)) ∧
    Distinct P B C E D (beforeRank P r) (triples z) ∧
    (j = 0 → parentPart z = noParent M) ∧
    (∀ k : N M, j = S k →
      parentLabel z = physicalLabel (along P L B C E D p u (S k)) ∧
      parentWord z = physicalWord P (along P L B C E D p u (S k)) ∧
      parentRank z = rungIndex P L u k) := by
  dsimp only
  rw [along_succ,alongStep]
  obtain ⟨ss,rr,pp,real,dist⟩ := packet_at_fields P B C E D (rungIndex P L u j)
    (asN M (read M p j.v)) (if j = 0 then noParent M else parentFrom P (along P L B C E D p u j))
  refine ⟨ss,rr,real,dist,fun h => pp.trans (ite_eq_left h),?_⟩
  intro k e
  subst j
  have pp' := pp.trans (ite_eq_right (sn k))
  have r' : rRank (along P L B C E D p u (S k)) = rungIndex P L u k := by
    rw [along_succ,alongStep]
    exact (packet_at_fields P B C E D (rungIndex P L u k) (asN M (read M p k.v)) _).2.1
  unfold parentLabel parentWord parentRank
  rw [pp']
  simp only [parentFrom,hi_cp,lo_cp,r',and_self]


def Owns (a L i u : M.obj) := M.mem u a ∧ ∃ d : N M, IU4102.rel L u d.v i

theorem owns_code (a L : M.obj) {i u : Γ → M.obj} (di : V A i) (du : V A u) :
    IU823FO.D A (fun x => Owns a L (i x) (u x)) := by
  apply (du.mem (V.const a)).and
  apply IU823FO.D.exN
  apply IU823FO.D.ex
  let d := (Num.norm (V.last A)).up
  let f := V.last A.up
  exact (((du.up.up.ord f).mem (V.const L)).congr (fun _ => (val_iff _ _ _).symm)).and
    (((d.v.ord di.up.up).mem f).congr (fun _ => (val_iff _ _ _).symm))

def owner (a L i : M.obj) := pick M.empty (Owns a L i)

theorem owner_code (a L : M.obj) {i : Γ → M.obj} (di : V A i) :
    V A (fun x => owner a L (i x)) :=
  V.pick (V.const M.empty) (owns_code a L di.up (V.last A))

theorem owner_read {a L W i : M.obj} (trees : AddressTrees M.omega a L W)
    {u : M.obj} {d : N M} (ua : M.mem u a) (atD : IU4102.rel L u d.v i) :
    owner a L i = u :=
  pick_spec (p:=Owns a L i) ⟨ua,d,atD⟩ (fun v ⟨va,e,vE⟩ =>
    (trees.spaced.noOverlap v u e.v d.v i va ua vE atD).1)

def allPacket (P : RawPlan M) (L W B C E D i : M.obj) (k : N M) :=
  if ∃ u, Owns P.a L i u then
    along P L B C E D (slotWord W i k) (rankIndex P (owner P.a L i)) (S (depth P.a L i))
  else packetAt P B C E D (rankIndex P i) k (noParent M)

theorem all_packet_code (P : RawPlan M) (L W B C E : M.obj)
    {D i : Γ → M.obj} {k : Γ → N M} (dD : V A D) (di : V A i) (dk : Num A k) :
    Num A (fun x => allPacket P L W B C E (D x) (i x) (k x)) :=
  Num.cond (IU823FO.D.ex (r:=fun t u => Owns P.a L (i t) u) (owns_code P.a L di.up (V.last A)))
    (along_code P L B C E dD (slot_word_code W di dk)
      (rank_index_code P (owner_code P.a L di)) (depth_code P.a L di).s)
    (packet_at_code P B C E dD (rank_index_code P di) dk (Num.const _))

theorem all_packet_free {P : RawPlan M} {L W B C E D i : M.obj} {k : N M}
    (free : ¬ ∃ (u n : M.obj), M.mem u P.a ∧ IU4102.rel L u n i) :
    allPacket P L W B C E D i k = packetAt P B C E D (rankIndex P i) k (noParent M) := by
  have e : ¬ ∃ u, Owns P.a L i u := fun ⟨u,ua,d,atD⟩ => free ⟨u,d.v,ua,atD⟩
  rw [allPacket,ite_eq_right e]

theorem all_packet_addressed {P : RawPlan M} {L W B C E D i u : M.obj} {k : N M}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a) {d : N M}
    (atD : IU4102.rel L u d.v i) :
    allPacket P L W B C E D i k =
      along P L B C E D (slotWord W i k) (rankIndex P u) (S d) := by
  rw [allPacket,ite_eq_left ⟨u,ua,d,atD⟩,owner_read trees ua atD,depth_read trees ua atD]

theorem exact_rung_index {P : RawPlan M} {L W u i : M.obj} {d : N M}
    (trees : AddressTrees M.omega P.a L W) (ua : M.mem u P.a) (atD : IU4102.rel L u d.v i) :
    rungIndex P L (rankIndex P u) d = rankIndex P i := by
  unfold rungIndex
  rw [(rank_index_actual ua).1,rung_read trees.ladders atD]

def packetRow (P : RawPlan M) (L W B C E D i : M.obj) :=
  graphSet M.omega (fun k => (allPacket P L W B C E D i (asN M k)).v)

def packets (P : RawPlan M) (L W B C E D : M.obj) :=
  graphSet P.a (packetRow P L W B C E D)

theorem packet_row_code (P : RawPlan M) (L W B C E : M.obj) {D i : Γ → M.obj}
    (dD : V A D) (di : V A i) :
    V A (fun x => packetRow P L W B C E (D x) (i x)) :=
  graphSet_code (V.const _) (all_packet_code P L W B C E dD.up di.up
    (Num.norm (V.last A))).v

/-- Concrete one same-model packet family for the entire ordinal
tower. Each addressed rank uses the genuine inverse physical word
map and the local child's ranked code along that word. Each free
rank uses the natural index itself. No independent packet choices
per requested Core cylinder enter this family. -/
theorem packet_roster_actual {P : RawPlan M} {L W B C E D : M.obj}
    (trees : AddressTrees M.omega P.a L W) :
    let F := packets P L W B C E D
    IU4102.graph F (IU4102.el P.a) (fun f => IU4103.maps f M.omega M.omega) ∧
    ∀ i, M.mem i P.a → ∀ k : N M,
      let q := allPacket P L W B C E D i k
      read M (read M F i) k.v = q.v ∧
      sRank q = beforeRank P (rankIndex P i) ∧ rRank q = rankIndex P i ∧
      LogicalRecord P B C E D (sRank q) (rRank q) (realize P B C E D q) := by
  have row (i : M.obj) : IU4103.maps (packetRow P L W B C E D i) M.omega M.omega ∧
      ∀ k : N M, read M (packetRow P L W B C E D i) k.v = (allPacket P L W B C E D i k).v := by
    obtain ⟨g,readQ⟩ := built_graph M.omega (P:=IU4102.el M.omega)
      (all_packet_code P L W B C E (V.const D) (V.const i) (Num.norm (V.root M))).v
      (fun k _ => (allPacket P L W B C E D i (asN M k)).ok)
    refine ⟨g,fun k => read_old g ((readQ k.v _).mpr ⟨k.ok,?_⟩)⟩
    rw [asN_v]
  obtain ⟨g,readA⟩ := built_graph P.a (P:=fun f => IU4103.maps f M.omega M.omega) (packet_row_code P L W B C E (V.const D) (V.root M))
    (fun i _ => (row i).1)
  refine ⟨g,fun i ia k => ⟨?_,?_⟩⟩
  · have rd := read_old g ((readA i _).mpr ⟨ia,rfl⟩)
    change read M (read M (packets P L W B C E D) i) k.v = _
    change read M (packets P L W B C E D) i = packetRow P L W B C E D i at rd
    rw [rd,(row i).2 k]
  · by_cases addr : ∃ (u : M.obj) (d : N M), M.mem u P.a ∧ IU4102.rel L u d.v i
    · obtain ⟨u,d,ua,atD⟩ := addr
      rw [all_packet_addressed trees ua atD]
      obtain ⟨s,r,_,typed,_,_⟩ := along_exact P L B C E D (slotWord W i k) (rankIndex P u) d
      rw [exact_rung_index trees ua atD] at s r typed
      exact ⟨s,r,realized_legal (s.symm ▸ typed)⟩
    · have no : ¬ ∃ (u n : M.obj), M.mem u P.a ∧ IU4102.rel L u n i := by
        rintro ⟨u,n,ua,rel⟩
        have relation := rel
        obtain ⟨f,uf,_⟩ := rel
        have lim := (IU4103.typed trees.ladders.1 uf).1.2
        exact addr ⟨u,⟨n,(trees.spaced.omegaSlots u ua lim n).mp ⟨_,relation⟩⟩,ua,relation⟩
      rw [all_packet_free no]
      obtain ⟨s,r,_,_,typed⟩ := packet_at_fields P B C E D (rankIndex P i) k (noParent M)
      exact ⟨s,r,realized_legal (s.symm ▸ typed)⟩

end IU4101PhysicalPacketRoster
