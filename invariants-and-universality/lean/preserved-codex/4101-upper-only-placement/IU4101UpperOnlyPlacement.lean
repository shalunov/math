import IU4101MixedPhysicalPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RawPayload IU4101ActualSuccessorNOR
open IU4101LookupBank IU4101RankLabelledDemands IU4101OrderedNumericWords
open IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101UpperFieldRoster
open IU4101UpperSemanticPlacement IU4101PhysicalLookupJoin IU4102.Native Classical
noncomputable section
namespace IU4101UpperOnlyPlacement
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 80000000
set_option maxRecDepth 18000

def edgeRow (P : RawPlan M) (T B C E D : M.obj) (body U upper bits i : N M) :=
  cp 1 (cp (cp body (restriction P T B C E D (withTests (look upper i) U))) (look bits i))

theorem edge_row_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (d : V A D)
    {body U upper bits i : Γ → N M} (db : Num A body) (du : Num A U)
    (dw : Num A upper) (ds : Num A bits) (di : Num A i) :
    Num A (fun x => edgeRow P T B C E (D x) (body x) (U x) (upper x) (bits x) (i x)) :=
  (Num.const 1).cp ((db.cp (restriction_code P T B C E d (with_tests_code (dw.look di) du))).cp (ds.look di))

def upperRequests (P : RawPlan M) (T B C E D : M.obj) (body U upper bits : N M) :=
  tab (lo upper) (edgeRow P T B C E D body U upper bits)

theorem upper_requests_read (P : RawPlan M) (T B C E D : M.obj) (body U upper bits : N M)
    {i : N M} (h : i < lo upper) :
    look (upperRequests P T B C E D body U upper bits) i = edgeRow P T B C E D body U upper bits i :=
  look_tab (a:=edgeRow P T B C E D body U upper bits) (graph_exists
    (edge_row_code P T B C E (V.const D) (Num.const body) (Num.const U) (Num.const upper)
      (Num.const bits) (Num.norm (V.root M)))) h

theorem upper_requests_separated {P : RawPlan M} {T B C E D : M.obj} {body U w bits : N M}
    (hf : ∀ i j : N M, i < lo w → j < lo w → i ≠ j →
      restriction P T B C E D (withTests (look w i) U) ≠
        restriction P T B C E D (withTests (look w j) U)) :
    Separated (upperRequests P T B C E D body U w bits) := by
  have l : lo (upperRequests P T B C E D body U w bits) = lo w := lo_tab _ _
  intro i j hi hj ne _ eq
  rw [upper_requests_read P T B C E D body U w bits (l ▸ hi),
    upper_requests_read P T B C E D body U w bits (l ▸ hj)] at eq
  apply hf i j (l ▸ hi) (l ▸ hj) ne
  simpa only [observed,edgeRow,lo_cp,hi_cp] using congrArg IU823FO.hi eq

theorem fixed_upper_only {P : RawPlan M} {T B C E D : M.obj} {table : Real M}
    (lookup : IU4101DualSuccessorPlacement.UniformLookup table) (upperRank body U w bits part bound : N M)
    (sep : Separated (upperRequests P T B C E D body U w bits)) :
    ∃ n : N M, lo n = part ∧ bound < n ∧
      ∀ i : N M, i < lo w →
        bit table (edgeWord upperRank (cp n body) (restriction P T B C E D (withTests (look w i) U))) =
          IU823FO.bool (look bits i) := by
  let f := upperRequests P T B C E D body U w bits
  let a := demands (S upperRank) upperRank f
  have ne : S upperRank ≠ upperRank := Ne.symm (ne_of_lt (next _))
  have d := actual_demands_distinct ne sep
  obtain ⟨n,hp,hb,rd⟩ := lookup a part bound d.1 d.2
  refine ⟨n,hp,hb,fun i hI => ?_⟩
  have fi : i < lo f := (show lo f = lo w from lo_tab _ _).symm ▸ hI
  have ai : i < lo a := (show lo a = lo f from lo_tab _ _).symm ▸ fi
  have h := rd i ai
  rw [address,pattern,desired,demands_read fi,lo_cp,hi_cp,evaluated_template,
    upper_requests_read P T B C E D body U w bits hI] at h
  have h1 : (1 : N M) ≠ 0 := nz
  simpa only [actualEdge,edgeRow,side,lo_cp,hi_cp,observed,h1,ite_false] using h

/-- Only upper tests are demanded at a bottom or limit endpoint. A
single actual fresh numeral realizes all upper bits from the true
semantic upper records, using the exact original complete test word
inside the endpoint's actual word. -/
theorem actual_upper_only {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (pZ : IU4102.val T (rank P.I r) (plane P T r))
    {table : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup table)
    (body U h bits part bound : N M)
    (hs : ∀ i : N M, i < lo h → sRank (look h i) = s)
    (hr : ∀ i : N M, i < lo h → rRank (look h i) = r)
    (all : ∀ m : N M, Hits (completeTestWord P T B C E D s r h) m → Hits U m)
    (different : ∀ i j : N M, i < lo h → j < lo h → i ≠ j →
      ¬ SemanticRecord P B C E D (look h i) (look h j)) :
    ∃ n : N M, lo n = part ∧ bound < n ∧
      ∀ i : N M, i < lo h →
        bit table (edgeWord r (cp n body) (restriction P T B C E D (withTests (look h i) U))) =
          IU823FO.bool (look bits i) :=
  fixed_upper_only lookup r body U h bits part bound (upper_requests_separated
    (fun i j hi hj ne same => different i j hi hj ne
      (physical_upper_reflects diagram tw lad ha dx sa ra sr pZ hi hj (hs i hi) (hs j hj) (hr i hi) (hr j hj) all same)))

end IU4101UpperOnlyPlacement
