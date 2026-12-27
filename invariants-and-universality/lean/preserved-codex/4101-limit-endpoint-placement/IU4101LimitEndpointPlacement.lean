import IU4101UpperOnlyPlacement
import IU4101LimitBranchInjective
import IU4101PhysicalCandidate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RawPayload IU4101ActualSuccessorNOR
open IU4101LookupBank IU4101RankLabelledDemands IU4101OrderedNumericWords IU4101ParentWordLift
open IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101UpperFieldRoster
open IU4101UpperSemanticPlacement IU4101PhysicalLookupJoin IU4101PhysicalLabelWord IU4101PhysicalCandidate
open IU4101SuccessorRecords IU4101OrdinalWords IU4101LimitMarkerDigits IU4101LimitFreeBranch IU4101LimitBranchInjective IU4102.Native Classical
noncomputable section
namespace IU4101LimitEndpointPlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 95000000
set_option maxRecDepth 19000

def liftedOldWord (P : RawPlan M) (L : M.obj) (r packets i : N M) :=
  let w := physicalWord P (look packets i)
  tab (lo w) (fun j => liftName P (rungIndex P L r i) r (look w j))

theorem lifted_old_word_code (P : RawPlan M) (L : M.obj) {r packets i : Γ → N M}
    (dr : Num A r) (dp : Num A packets) (di : Num A i) :
    Num A (fun x => liftedOldWord P L (r x) (packets x) (i x)) :=
  let w := word_code P (dp.look di)
  w.lo.tab (lift_name_code P (rung_index_code P L dr di).up dr.up
    (w.up.look (Num.norm (V.last A))))

def liftedPathWords (P : RawPlan M) (L : M.obj) (r packets : N M) :=
  iter (IU4101RecordKeyFilter.emptyNum M) (fun i z => append z (liftedOldWord P L r packets i)) (lo packets)

theorem lifted_path_words_code (P : RawPlan M) (L : M.obj) {r packets : Γ → N M}
    (dr : Num A r) (dp : Num A packets) :
    Num A (fun x => liftedPathWords P L (r x) (packets x)) :=
  Num.iter (s:=fun x i z => append z (liftedOldWord P L (r x) (packets x) i))
    (Num.const (IU4101RecordKeyFilter.emptyNum M)) dp.lo
    (append_code (Num.norm (V.last A.up))
      (lifted_old_word_code P L dr.up.up dp.up.up (Num.norm (V.last A)).up))

def oldLabels (packets : N M) := tab (lo packets) (fun i => physicalLabel (look packets i))

theorem old_labels_code {p : Γ → N M} (dp : Num A p) :
    Num A (fun x => oldLabels (p x)) :=
  dp.lo.tab (label_code (dp.up.look (Num.norm (V.last A))))

def endpointLabelBody (packets free : N M) := cp (lo free) (cp (lo packets) (oldLabels packets))

def endpointWord (P : RawPlan M) (L : M.obj) (r packets free : N M) :=
  append (liftedPathWords P L r packets) free

theorem complete_free_word_kept (P : RawPlan M) (L : M.obj) (r packets free : N M) {v : N M} :
    Hits free v → Hits (endpointWord P L r packets free) v :=
  hits_right (liftedPathWords P L r packets)

def oldPrefixGraph (P : RawPlan M) (B C E D : M.obj) (packets : N M) :=
  IU311Internal.tab M (lo packets).v (fun j => realize P B C E D (look packets (asN M j)))

theorem old_prefix_read (P : RawPlan M) (B C E D : M.obj) (packets : N M) :
    IU311Internal.On M (lo packets).v (oldPrefixGraph P B C E D packets) ∧
    ∀ j : N M, j < lo packets → read M (oldPrefixGraph P B C E D packets) j.v =
      realize P B C E D (look packets j) := by
  have g := IU311Internal.tab_spec (lo packets).v (realize_code P B C E (V.const D)
    ((Num.const packets).look (Num.norm (V.root M))))
  exact ⟨g.1,fun j h => by simpa only [oldPrefixGraph,asN_v] using g.2 j.v h⟩

/-- Actual limit occurrence construction on the original logical
tree: choose all upper bits at once by the exposed start scalar,
then produce the original line of successor records, preserving
exactly its entire coded old pref and putting the free word
behind it. The later physical address map is not identified with
this logical record line. -/
theorem actual_limit_occurrence {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {r t : N M} (ra : active P r) (ta : active P t)
    (lr : IU4102.lim (rank P.I r)) (rt : IU4102.succ (rank P.I r) (rank P.I t))
    (pZ : IU4102.val T (rank P.I t) (plane P T t))
    {table : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    (packets upper bits part bound : N M)
    (oldKeys : ∀ i : N M, i < lo packets → Distinct P B C E D (sRank (look packets i)) (triples (look packets i)))
    (oldRanks : ∀ i : N M, i < lo packets → rRank (look packets i) = rungIndex P L r i)
    (us : ∀ i : N M, i < lo upper → sRank (look upper i) = r)
    (ut : ∀ i : N M, i < lo upper → rRank (look upper i) = t)
    (ud : ∀ i j : N M, i < lo upper → j < lo upper → i ≠ j →
      ¬ SemanticRecord P B C E D (look upper i) (look upper j)) :
    let free := completeTestWord P T B C E D r t upper
    let U := endpointWord P L r packets free
    let pref := oldPrefixGraph P B C E D packets
    ∃ n : N M, lo n = part ∧ bound < n ∧
    let f := extendLine P L W B C E D r (lo packets) n (lo free) pref (wordAt P B C E D r free)
    IU4102.lim (rank P.I r) ∧ IU311Internal.On M M.omega f ∧
    (∀ j : N M, LogicalRecord P B C E D (sRank (look packets j)) (rungIndex P L r j) (read M f j.v)) ∧
    (∀ j : N M, j < lo packets → read M f j.v = realize P B C E D (look packets j)) ∧
    (∀ i : N M, i < lo upper →
      bit table (edgeWord t (cp n (endpointLabelBody packets free))
        (restriction P T B C E D (withTests (look upper i) U))) = IU823FO.bool (look bits i)) := by
  let free := completeTestWord P T B C E D r t upper
  let U := endpointWord P L r packets free
  let pref := oldPrefixGraph P B C E D packets
  have tests_in : ∀ m : N M, Hits free m → Hits U m := fun _ h => complete_free_word_kept P L r packets free h
  obtain ⟨n,hp,hb,readBits⟩ := IU4101UpperOnlyPlacement.actual_upper_only diagram tw lad ha dx ra ta rt pZ
    lookup (endpointLabelBody packets free) U upper bits part bound us ut tests_in ud
  have rdOld := (old_prefix_read P B C E D packets).2
  have old (j : N M) (h : j < lo packets) :
      LogicalRecord P B C E D (sRank (look packets j)) (rungIndex P L r j) (read M pref j.v) := by
    rw [rdOld j h,←oldRanks j h]
    exact realized_legal (oldKeys j h)
  obtain ⟨f,typed,before,_⟩ := actual_free_logical_line P L W B C E D r (lo packets) n (lo free)
    pref (wordAt P B C E D r free) (fun j => sRank (look packets j)) old
  exact ⟨n,hp,hb,lr,f,typed,fun j h => (before j h).trans (rdOld j h),readBits⟩

end IU4101LimitEndpointPlacement
