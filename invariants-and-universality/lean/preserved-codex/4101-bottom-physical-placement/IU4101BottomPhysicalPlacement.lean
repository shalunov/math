import IU4101BottomOrdinalWire

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101OrdinalAlphabet IU4101MarkerSpine IU4101RawPayload IU4101LimitLocation
open IU4101BottomOrdinalWire IU4101BottomRecords IU4101BottomWords IU4101UpperOnlyPlacement
open IU4101UpperFieldRoster IU4101RenderedRestrictionWords IU4101PhysicalLookupJoin
open IU4101RankLabelledDemands IU4101ActualRankQueries IU4102.Native IU4101LimitRungClasses
open IU4101ActualSuccessorNOR IU4101PhysicalRecordRestriction IU4101OrderedNumericWords
open Classical
noncomputable section
namespace IU4101BottomPhysicalPlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def namesWord (P : RawPlan M) (s U : N M) :=
  tab (lo U) (fun j => bottomIndex P s (look U j))

theorem names_word_code (P : RawPlan M) {s U : Γ → N M} (ds : Num A s) (du : Num A U) :
    Num A (fun x => namesWord P (s x) (U x)) :=
  Num.tab du.lo (bottom_index_code P ds.up (du.up.look (Num.norm (V.last A))))

theorem names_word_read (P : RawPlan M) (s U : N M) {j : N M} (h : j < lo U) :
    look (namesWord P s U) j = bottomIndex P s (look U j) :=
  look_tab (a:=fun i => bottomIndex P s (look U i))
    (graph_exists (bottom_index_code P (Num.const s)
      ((Num.const U).look (Num.norm (V.root M))))) h

def testWord (P : RawPlan M) (T B C E D : M.obj) (s r w : N M) :=
  IU4101TwoSortStage.snoc (completeTestWord P T B C E D s r w) (defaultName s)

theorem generic_pool_cylinder {W Pool K f : M.obj}
    (pool : IU311Internal.GenericRawPool M W Pool K f) {m : N M} (x : Real M) (width : N M)
    (part : lo m = IU821FO.Cyl x width) (n : N M) (w : M.obj) :
    IU311Internal.Near M width x.v (payload Pool m n w) := by
  intro i hi
  rw [payload,pool.graph,IU311Internal.poolMap_read]
  have eq : IU311Internal.poolPrefix (S m) = IU821FO.Cyl x width := by
    rw [IU311Internal.poolPrefix,ite_eq_right (sn _),pred_s,part]
  have e := IU311Internal.prefix_word_reaches (S m) x width
    (IU311Internal.taggedCore M f (S m) (wordName n w)) eq i hi
  have ee : bit x i = 1 ↔ bit (IU311Internal.physicalPool M f (S m) (wordName n w)) i = 1 := by
    change bit x i = 1 ↔ bit (IU311Internal.prependReal (IU311Internal.poolPrefix (S m))
      (IU311Internal.taggedCore M f (S m) (wordName n w))) i = 1
    rw [e]
  exact IU821FO.bit_one.symm.trans (ee.trans IU821FO.bit_one)

/-- The actual all-rank upper-edge word at zero renders to an original
nonempty bottom record and a payload in any requested physical bank
cylinder, without using any of the reserved empty records. -/
theorem actual_bottom_vertex {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (zv : IU4102.void (rank P.I s))
    (pZ : IU4102.val T (rank P.I r) (plane P T r))
    {table : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    {S₀ Pool K₀ f : M.obj} (pool : IU311Internal.GenericRawPool M S₀ Pool K₀ f)
    (x : Real M) (width h bits bound : N M)
    (hs : ∀ i : N M, i < lo h → sRank (look h i) = s)
    (hr : ∀ i : N M, i < lo h → rRank (look h i) = r)
    (different : ∀ i j : N M, i < lo h → j < lo h → i ≠ j →
      ¬ IU4101UpperSemanticPlacement.SemanticRecord P B C E D (look h i) (look h j)) :
    let z := rank P.I s
    let U := testWord P T B C E D s r h
    let V := wordAt z D (namesWord P s U)
    ∃ m : N M, bound < m ∧ 0 < lo U ∧
      PrintedRecord Pool z D (payload Pool m (lo U) V) ∧
      IU311Internal.Near M width x.v (payload Pool m (lo U) V) ∧
      (∀ j : N M, payload Pool m (lo U) V ≠ payload Pool j 0 M.empty) ∧
      (∀ i : N M, i < lo U →
        read M V i.v = (nameAt z D (bottomIndex P s (look U i))).v ∧
        symbolAt P B C E D s (look U i) =
          M.ordered (pathValue (single s))
            (leafValue P B C E D (single s) (bottomIndex P s (look U i)))) ∧
      ∀ i : N M, i < lo h →
        bit table (edgeWord r (cp m (lo U)) (restriction P T B C E D (withTests (look h i) U))) =
          IU823FO.bool (look bits i) := by
  dsimp only
  let z := rank P.I s
  let U := testWord P T B C E D s r h
  let w := namesWord P s U
  let V := wordAt z D w
  have all : ∀ m : N M, Hits (completeTestWord P T B C E D s r h) m → Hits U m :=
    fun _ => older_snoc (defaultName s)
  obtain ⟨m,part,bound',edges⟩ := actual_upper_only diagram tw lad ha dx sa ra sr pZ
    lookup (lo U) U h bits (IU821FO.Cyl x width) bound hs hr all different
  obtain ⟨k,hk,_⟩ := hits_snoc (completeTestWord P T B C E D s r h) (defaultName s)
  have nonempty : 0 < lo U := (zero_le k).elim (fun e => e ▸ hk) (fun u => IU823FO.trans u hk)
  have len : lo w = lo U := lo_tab _ _
  have lV : Word (lo U) V := len ▸ (word_at_is_word z D w).1
  have names : ∀ i, M.mem i (lo U).v → letters z D (read M V i) := by
    intro i hi
    exact ⟨look w (asN M i),(word_at_is_word z D w).2 _ (len.symm ▸ hi)⟩
  refine ⟨m,bound',nonempty,⟨m,lo U,V,lV,names,rfl⟩,generic_pool_cylinder pool x width part _ _,
    fun j => reserved_ne_nonempty pool.raw lV (Ne.symm (ne_of_lt nonempty)),fun i hi => ⟨?_,?_⟩,edges⟩
  · have e := (word_at_is_word z D w).2 i.v (len.symm ▸ hi)
    rwa [asN_v,names_word_read P s U hi] at e
  · exact bottom_name_shape sa zv

end IU4101BottomPhysicalPlacement
