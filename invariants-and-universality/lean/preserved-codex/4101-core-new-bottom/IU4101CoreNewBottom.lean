import IU4101AlignedBottomPlacement
import IU4101AlignedBottomFresh
import IU4101FreeFreshMatch

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101OrdinalAlphabet IU4101MarkerSpine IU4101RawPayload IU4101LimitLocation
open IU4101BottomOrdinalWire IU4101BottomRecords IU4101BottomWords IU4101UpperOnlyPlacement
open IU4101UpperFieldRoster IU4101RenderedRestrictionWords IU4101PhysicalLookupJoin
open IU4101RankLabelledDemands IU4101ActualRankQueries IU4102.Native IU4101LimitRungClasses
open IU4101ActualSuccessorNOR IU4101PhysicalRecordRestriction IU4101OrderedNumericWords
open IU4101BottomPhysicalPlacement IU4101LookupPoolAlignment IU4101BottomBoard
open IU4101AlignedBottomPlacement IU4101AlignedBottomFresh IU4101FreeFreshMatch
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension
open IU4101CanonicalBottomBank IU4101FreeSlotAction Classical
noncomputable section
namespace IU4101CoreNewBottom
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 160000000
set_option maxRecDepth 28000

/-- On the very aligned bank used by the original Core proof,
realize a fresh, nonreserved bottom cylinder by an actual source
slot and append its exact requested target slot. All given upper
record tests are solved by the same original lookup, not a second
table. -/
theorem actual_new_bottom_match {P : RawPlan M}
    {L C E Q W T A₀ G K M' B F' SS Y p D P₀ K₀ U z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (zv : IU4102.void (rank P.I s))
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (zz : IU4102.void z)
    (pZ : IU4102.val T (rank P.I r) (plane P T r))
    {table : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    (raw : IU311Internal.Raw M P₀ K₀)
    (act : TreeAction M.omega P.a L W U)
    {w l : N M} (old : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (newTarget : ¬ TargetUsed w (cp s l)) (x : Real M) (width h bits : N M)
    (hs : ∀ i : N M, i < lo h → sRank (look h i) = s)
    (hr : ∀ i : N M, i < lo h → rRank (look h i) = r)
    (different : ∀ i j : N M, i < lo h → j < lo h → i ≠ j →
      ¬ IU4101UpperSemanticPlacement.SemanticRecord P B C E D (look h i) (look h j)) :
    let zero := rank P.I s
    let U := testWord P T B C E D s r h
    let word := wordAt zero D (namesWord P s U)
    ∃ k m : N M,
      valueAt (Aligned P₀) zero D k = payload (Aligned P₀) m (lo U) word ∧
      IU311Internal.Near M width x.v (valueAt (Aligned P₀) zero D k) ∧
      (∀ j : N M, valueAt (Aligned P₀) zero D k ≠ payload (Aligned P₀) j 0 M.empty) ∧
      (∀ i : N M, i < lo h →
        bit table (edgeWord r (cp m (lo U)) (restriction P T B C E D (withTests (look h i) U))) =
          IU823FO.bool (look bits i)) ∧
      let v := appendPair w (cp s k) (cp s l)
      Pre w v ∧ ClosedShape P L W v ∧
        ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V v := by
  let zero := rank P.I s
  let U := testWord P T B C E D s r h
  let names := namesWord P s U
  let word := wordAt zero D names
  let bound := bottomCap (Aligned P₀) zero D w
  obtain ⟨m,fresh,nz,pr,near,noReserve,_,edges⟩ :=
    aligned_bottom_vertex diagram tw lad ha dx sa ra sr zv pZ lookup raw x width h bits bound hs hr different
  have len : lo names = lo U := lo_tab _ _
  have typed : Word (lo U) word := len ▸ (word_at_is_word zero D names).1
  have legal : ∀ j, M.mem j (lo U).v → letters zero D (read M word j) := by
    intro j hj
    exact ⟨look names (asN M j),(word_at_is_word zero D names).2 _ (len.symm ▸ hj)⟩
  obtain ⟨k,eq,free⟩ := fresh_value_slot (aligned_raw raw).1 typed legal fresh
  have fr : unaddressed P.a L zero := by
    rintro ⟨i,n,ia,in'⟩
    exact tripleRankPositive P.H P.hw zz (allocated _ _ _ in') zv
  exact ⟨k,m,eq,eq.symm ▸ near,fun j => eq.symm ▸ noReserve j,edges,
    free_fresh_match sa fr act old com free newTarget⟩

end IU4101CoreNewBottom
