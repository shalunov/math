import IU4101BottomPhysicalPlacement
import IU4101LookupPoolAlignment

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101OrdinalAlphabet IU4101MarkerSpine IU4101RawPayload IU4101LimitLocation
open IU4101BottomOrdinalWire IU4101BottomRecords IU4101BottomWords IU4101UpperOnlyPlacement
open IU4101UpperFieldRoster IU4101RenderedRestrictionWords IU4101PhysicalLookupJoin
open IU4101RankLabelledDemands IU4101ActualRankQueries IU4102.Native IU4101LimitRungClasses
open IU4101ActualSuccessorNOR IU4101PhysicalRecordRestriction IU4101OrderedNumericWords
open IU4101BottomPhysicalPlacement IU4101LookupPoolAlignment IU4101BottomBoard
open Classical
noncomputable section
namespace IU4101AlignedBottomPlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

/-- The original fixed lookup produces a nonreserved bottom record
in an arbitrary true finite real cylinder of the same aligned pool
used by the actual pinned Core section. The original upper bits
remain simultaneously prescribed. -/
theorem aligned_bottom_vertex {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (zv : IU4102.void (rank P.I s))
    (pZ : IU4102.val T (rank P.I r) (plane P T r))
    {table : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    {P₀ K₀ : M.obj} (raw : IU311Internal.Raw M P₀ K₀)
    (x : Real M) (width h bits bound : N M)
    (hs : ∀ i : N M, i < lo h → sRank (look h i) = s)
    (hr : ∀ i : N M, i < lo h → rRank (look h i) = r)
    (different : ∀ i j : N M, i < lo h → j < lo h → i ≠ j →
      ¬ IU4101UpperSemanticPlacement.SemanticRecord P B C E D (look h i) (look h j)) :
    let z := rank P.I s
    let U := testWord P T B C E D s r h
    let V := wordAt z D (namesWord P s U)
    ∃ m : N M, bound < m ∧ 0 < lo U ∧
      PrintedRecord (Aligned P₀) z D (payload (Aligned P₀) m (lo U) V) ∧
      IU311Internal.Near M width x.v (payload (Aligned P₀) m (lo U) V) ∧
      (∀ j : N M, payload (Aligned P₀) m (lo U) V ≠ payload (Aligned P₀) j 0 M.empty) ∧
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
  refine ⟨m,bound',nonempty,⟨m,lo U,V,lV,names,rfl⟩,?_,
    fun j => reserved_ne_nonempty (aligned_raw raw).1 lV (Ne.symm (ne_of_lt nonempty)),fun i hi => ⟨?_,?_⟩,edges⟩
  · let physical := IU4101Dictionary.node x width
    have shape : lo m = physical := part
    have plen : lo physical = width := lo_tab _ _
    have p := payload_fits_its_part raw m (lo U) V
    rw [shape,plen] at p
    exact fun i hi => (near_of_same_word (real_fits_node x width) (real_fits_word physical) i (plen.symm ▸ hi)).trans (p i hi)
  · have e := (word_at_is_word z D w).2 i.v (len.symm ▸ hi)
    rwa [asN_v,names_word_read P s U hi] at e
  · exact bottom_name_shape sa zv

end IU4101AlignedBottomPlacement
