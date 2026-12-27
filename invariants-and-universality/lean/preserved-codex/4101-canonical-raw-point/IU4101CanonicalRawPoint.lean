import IU4101CanonicalLimitRoster
import IU4101CanonicalBottomBank

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101RawCoordinates IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101OrderedNumericWords
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101PhysicalEdgeRows
open IU4101CanonicalLimitRoster IU4101CanonicalBottomBank IU4101PhysicalPacketRoster IU4101PhysicalLabelWord
open IU4102.Native Classical
noncomputable section
namespace IU4101CanonicalRawPoint
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def zeroDomain (P : RawPlan M) := IU311Internal.cut M P.a IU4102.void

def limitDomain (P : RawPlan M) := IU311Internal.cut M P.a IU4102.lim

def baseFamily (P : RawPlan M) (Pool D : M.obj) :=
  graphSet (zeroDomain P) (fun i => zeroPayload Pool i D)

theorem base_family_code (P : RawPlan M) {Pool D : Γ → M.obj}
    (p : V A Pool) (dD : V A D) :
    V A (fun t => baseFamily P (Pool t) (D t)) :=
  graphSet_code (V.const _) (zero_payload_code p.up (V.last A) dD.up)

def limitFamily (P : RawPlan M) (L W B C E D : M.obj) :=
  graphSet (limitDomain P) (fun i => limitRow P L W B C E D (rankIndex P i))

theorem limit_family_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj} (dD : V A D) :
    V A (fun t => limitFamily P L W B C E (D t)) :=
  graphSet_code (V.const _) (limit_row_code P L W B C E dD.up (rank_index_code P (V.last A)))

theorem actual_endpoints {P : RawPlan M} {Pool K L W B C E D z : M.obj}
    (raw : IU311Internal.Raw M Pool K)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j) :
    Endpoints P (baseFamily P Pool D) (limitFamily P L W B C E D) := by
  have zeroDef (i : M.obj) : M.mem i (zeroDomain P) ↔ M.mem i P.a ∧ IU4102.void i :=
    IU311Internal.mem_cut _ (zero_code (V.root M)) _
  have limitDef (i : M.obj) : M.mem i (limitDomain P) ↔ M.mem i P.a ∧ IU4102.lim i :=
    IU311Internal.mem_cut _ (limit_code (V.root M)) _
  obtain ⟨gb,_⟩ := built_graph (zeroDomain P) (P:=IU4101BottomBoard.ZeroRoster M)
    (zero_payload_code (V.const Pool) (V.root M) (V.const D)) (fun i iz => by
      have e := (rank_index_actual ((zeroDef i).mp iz).1).1
      have h := (actual_zero_bank (P:=P) (D:=D) raw (rankIndex P i)).1
      rwa [e] at h)
  obtain ⟨gl,_⟩ := built_graph (limitDomain P)
    (P:=fun f => IU4102.graph f (IU4102.el M.omega) (fun p => IU4103.maps p M.omega M.omega))
    (limit_row_code P L W B C E (V.const D) (rank_index_code P (V.root M))) (fun i il => by
      obtain ⟨ia,li⟩ := (limitDef i).mp il
      obtain ⟨eq,ar⟩ := rank_index_actual ia
      exact (limit_roster_actual trees zz allocated ar (eq.symm ▸ li)).1)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro q h
    obtain ⟨i,y,iz,yt,p⟩ := gb.1 q h
    exact ⟨i,y,(zeroDef i).mp iz,yt,p⟩
  · intro i iz
    exact gb.2 i ((zeroDef i).mpr iz)
  · intro q h
    obtain ⟨i,y,il,yt,p⟩ := gl.1 q h
    exact ⟨i,y,(limitDef i).mp il,yt,p⟩
  · intro i il
    exact gl.2 i ((limitDef i).mpr il)

def limitViewAt (P : RawPlan M) (L W B C E D : M.obj) (r j : N M) :=
  let t := IU4101CanonicalLimitRoster.codeAt P L W B C E D r j
  IU4101CanonicalLimitPacket.view P L B C E D r (lo t) (lo (hi t)) (hi (hi t))

theorem limit_view_code (P : RawPlan M) (L W B C E : M.obj) {D : Γ → M.obj}
    {r j : Γ → N M} (dD : V A D) (dr : Num A r) (dj : Num A j) :
    Num A (fun t => limitViewAt P L W B C E (D t) (r t) (j t)) := by
  let q := IU4101CanonicalLimitRoster.code_at_code P L W B C E dD dr dj
  let b := old_packets_code P L B C E dD dr q.lo
  let v := q.hi.hi
  exact (q.hi.lo.cp (v.lo.cp (b.lo.cp (old_labels_code b)))).cp
    (append_code (lifted_path_words_code P L dr b) v)

def lowerView (P : RawPlan M) (Pool L W B C E D i : M.obj) (j : N M) :=
  let r := rankIndex P i
  if IU4102.void i then bottomView Pool i D r j
  else if IU4102.lim i then limitViewAt P L W B C E D r j
  else let q := allPacket P L W B C E D i j
       cp (physicalLabel q) (physicalWord P q)

theorem lower_view_code (P : RawPlan M) (L W B C E : M.obj) {Pool D i : Γ → M.obj}
    {j : Γ → N M} (p : V A Pool) (dD : V A D) (di : V A i) (dj : Num A j) :
    Num A (fun t => lowerView P (Pool t) L W B C E (D t) (i t) (j t)) := by
  let r := rank_index_code P di
  let q := all_packet_code P L W B C E dD di dj
  exact Num.cond (zero_code di) (bottom_view_code p di dD r dj)
    (Num.cond (limit_code di) (limit_view_code P L W B C E dD r dj)
      ((label_code q).cp (word_code P q)))

def wordsRow (P : RawPlan M) (Pool L W B C E D i : M.obj) :=
  graphSet M.omega (fun j => (lowerView P Pool L W B C E D i (asN M j)).v)

theorem words_row_code (P : RawPlan M) (L W B C E : M.obj) {Pool D i : Γ → M.obj}
    (p : V A Pool) (dD : V A D) (di : V A i) :
    V A (fun t => wordsRow P (Pool t) L W B C E (D t) (i t)) :=
  graphSet_code (V.const _) (lower_view_code P L W B C E p.up dD.up di.up
    (Num.norm (V.last A))).v

def words (P : RawPlan M) (Pool L W B C E D : M.obj) :=
  graphSet P.a (wordsRow P Pool L W B C E D)

def output (P : RawPlan M) (Pool L W T B C E D : M.obj) (table : Real M) :=
  rawGenerated P T B C E D (packets P L W B C E D) (words P Pool L W B C E D)
    (baseFamily P Pool D) (limitFamily P L W B C E D) table

theorem output_in_model {P : RawPlan M} {Pool K L W T B C E D z : M.obj}
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j) :
    M.mem (output P Pool L W T B C E D table) P.X :=
  (actual_generated_raw (P:=P) T B C E D _ _ _ _ table (actual_endpoints raw trees zz allocated)).1

/-- The actual single canonical same-carrier raw point is defined by
the complete zero payload bank, the genuine internal limit paths,
and the one original lookup table acting on the full actual
parented successor records. This is a raw point producer, not yet
the Borel Core-reindexing theorem or comparison of prefix values. -/
theorem actual_canonical_point {P : RawPlan M} {Pool K L W T B C E z : M.obj}
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j) :
    ∃ G, IU4102.graph G (IU4102.el P.X) (IU4102.el P.X) ∧
      ∀ D X, IU4102.val G D X ↔ M.mem D P.X ∧ X = output P Pool L W T B C E D table := by
  let w := graphSet_code (V.const P.a) (words_row_code P L W B C E (V.const Pool)
    (V.root M).up (V.last (base M)))
  let packetsCode := graphSet_code (V.const P.a) (packet_row_code P L W B C E
    (V.root M).up (V.last (base M)))
  let D := V.root M
  have outCode : V (base M) (fun D => output P Pool L W T B C E D table) :=
    graphSet_code (V.const P.a) (raw_rank_code P T B C E D.up packetsCode.up w.up
      (base_family_code P (V.const Pool) D).up (limit_family_code P L W B C E D).up
      (RV.const table) (V.last (base M)))
  exact graph_exact P.X (P:=IU4102.el P.X) outCode
    (fun D _ => output_in_model (D:=D) raw table trees zz allocated)

end IU4101CanonicalRawPoint
