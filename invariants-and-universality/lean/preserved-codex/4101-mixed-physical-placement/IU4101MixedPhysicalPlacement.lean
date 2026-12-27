import IU4101UpperSemanticPlacement
import IU4101PhysicalCandidate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RawPayload IU4101ActualSuccessorNOR
open IU4101LookupBank IU4101RankLabelledDemands IU4101OrderedNumericWords IU4101MixedLookup
open IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLabelWord
open IU4101UpperFieldRoster IU4101UpperSemanticPlacement IU4101PhysicalLookupJoin IU4101PhysicalInteger
open IU4101LowerFamilyPlacement IU4101PhysicalMainWindow IU4101PhysicalCandidate IU4101SuccessorRecords IU4102.Native Classical
noncomputable section
namespace IU4101MixedPhysicalPlacement
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 95000000
set_option maxRecDepth 19000

def lowerRow (w b i : N M) := cp 0 (cp (look w i) (look b i))
def upperRow (w b i : N M) := cp 1 (cp (look w i) (look b i))

def leftRequests (w b : N M) := tab (lo w) (lowerRow w b)
def rightRequests (w b : N M) := tab (lo w) (upperRow w b)

def requests (l h b c : N M) := append (leftRequests l b) (rightRequests h c)

theorem reads_left (l h b c : N M) {i : N M} (hI : i < lo l) :
    look (requests l h b c) i = lowerRow l b i := by
  have x : i < lo (leftRequests l b) := (lo_tab _ _).symm ▸ hI
  have y := (append_left (leftRequests l b) (rightRequests h c)).2 i x
  exact y.trans (look_tab (a:=lowerRow l b) (graph_exists
    (show IU823FO.Num (base M) (fun j => lowerRow l b (asN M j)) from
      let j := Num.norm (V.root M)
      (Num.const 0).cp (((Num.const l).look j).cp ((Num.const b).look j)))) hI)

theorem reads_right (l h b c : N M) {i : N M} (hI : i < lo h) :
    look (requests l h b c) (plus (lo l) i) = upperRow h c i := by
  have x : i < lo (rightRequests h c) := (lo_tab _ _).symm ▸ hI
  have y := append_read_right (leftRequests l b) (rightRequests h c) x
  have e : lo (leftRequests l b) = lo l := lo_tab _ _
  rw [e] at y
  exact y.trans (look_tab (a:=upperRow h c) (graph_exists
    (show IU823FO.Num (base M) (fun j => upperRow h c (asN M j)) from
      let j := Num.norm (V.root M)
      (Num.const 1).cp (((Num.const h).look j).cp ((Num.const c).look j)))) hI)

theorem request_len (l h b c : N M) : lo (requests l h b c) = plus (lo l) (lo h) := by
  unfold requests
  rw [append_length,show lo (leftRequests l b) = lo l from lo_tab _ _,
    show lo (rightRequests h c) = lo h from lo_tab _ _]

theorem left_compiled {P : RawPlan M} (T B C E D : M.obj) (q l b i : N M) :
    side (compileRow P T B C E D q (lowerRow l b i)) = 0 ∧
      observed (compileRow P T B C E D q (lowerRow l b i)) = lowerView P T B C E D q l i := by
  simp only [compileRow,lowerRow,side,observed,lo_cp,hi_cp,lowerView,lab,IU4101LowerFamilyPlacement.word,ite_true,and_self]

theorem right_compiled {P : RawPlan M} (T B C E D : M.obj) (q h c i : N M) :
    side (compileRow P T B C E D q (upperRow h c i)) ≠ 0 ∧
      hi (observed (compileRow P T B C E D q (upperRow h c i))) =
        restriction P T B C E D (withTests (look h i) (physicalWord P q)) := by
  have n : (1 : N M) ≠ 0 := nz
  simp only [compileRow,upperRow,side,observed,lo_cp,hi_cp,n,ite_false,and_true]
  exact n

theorem mixed_rows_separated {P : RawPlan M} (T B C E D : M.obj) (q l h b c : N M)
    (left : ∀ i j : N M, i < lo l → j < lo l → i ≠ j →
      lowerView P T B C E D q l i ≠ lowerView P T B C E D q l j)
    (right : ∀ i j : N M, i < lo h → j < lo h → i ≠ j →
      restriction P T B C E D (withTests (look h i) (physicalWord P q)) ≠
        restriction P T B C E D (withTests (look h j) (physicalWord P q))) :
    Separated (physicalDemands P T B C E D q (requests l h b c)) := by
  let w := requests l h b c
  let u := physicalDemands P T B C E D q w
  have len : lo u = lo w := lo_tab _ _
  intro i j hI hJ diff sideEq valueEq
  have iw : i < lo w := len ▸ hI
  have jw : j < lo w := len ▸ hJ
  have di := physical_demands_read P T B C E D q w iw
  have dj := physical_demands_read P T B C E D q w jw
  rw [di,dj] at sideEq valueEq
  have ei := append_index_cases (lo l) (lo h) i ((request_len l h b c) ▸ iw)
  have ej := append_index_cases (lo l) (lo h) j ((request_len l h b c) ▸ jw)
  rcases ei with li|⟨a,ar,ea⟩ <;> rcases ej with lj|⟨z,zr,ez⟩
  · rw [reads_left l h b c li,reads_left l h b c lj] at valueEq
    rw [(left_compiled T B C E D q l b i).2,(left_compiled T B C E D q l b j).2] at valueEq
    exact left i j li lj diff valueEq
  · rw [reads_left l h b c li,ez,reads_right l h b c zr] at sideEq
    exact (right_compiled T B C E D q h c z).1 (sideEq.mp (left_compiled T B C E D q l b i).1)
  · rw [ea,reads_right l h b c ar,reads_left l h b c lj] at sideEq
    exact (right_compiled T B C E D q h c a).1 (sideEq.mpr (left_compiled T B C E D q l b j).1)
  · rw [ea,ez,reads_right l h b c ar,reads_right l h b c zr] at valueEq
    have az : a ≠ z := fun e => diff (ea.trans ((congrArg (plus (lo l)) e).trans ez.symm))
    have v := congrArg hi valueEq
    rw [(right_compiled T B C E D q h c a).2,(right_compiled T B C E D q h c z).2] at v
    exact right a z ar zr az v

theorem slots_commute (q a l : N M) :
    setTriples (setMain q a) l = setMain (setTriples q l) a := by
  simp only [setTriples,setMain,sRank,rRank,tests,parentPart,recordPart,integer,main,triples,
    IU4101RenderedRestrictionWords.datum,lo_cp,hi_cp]

def preCandidate (P : RawPlan M) (T B C E D : M.obj) (s r q l h : N M) :=
  placed P B C E D (setMain q (completeTestWord P T B C E D s r h)) l

theorem upper_tests_in_candidate (P : RawPlan M) (T B C E D : M.obj) (s r q l h : N M) {k : N M}
    (a : Hits (completeTestWord P T B C E D s r h) k) :
    Hits (physicalWord P (preCandidate P T B C E D s r q l h)) k := by
  unfold preCandidate placed
  rw [(set_main_exact q _).1,slots_commute]
  exact actual_window_hits P _ _ k a

/-- Mixed one-vertex placement for the genuine physical successor bank:
one arbitrarily fresh scalar realizes the entire consistent finite
roster of lower and upper bits from distinct semantic endpoints.
No separation of evaluated indices, proposed conditions, or
particular finite lengths are assumed. This is the ordinary new
vertex step, not placement of class blocks or a whole dense fusion. -/
theorem actual_mixed_vertex {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r t : N M} (sa : active P s) (ra : active P r) (ta : active P t)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (rt : IU4102.succ (rank P.I r) (rank P.I t)) (pZ : IU4102.val T (rank P.I t) (plane P T t))
    {tab' : Real M} (lookup : IU4101DualSuccessorPlacement.UniformLookup tab')
    (q l h b c part bound : N M) (qRank : sRank q = s) (qNewRank : rRank q = r)
    (low : ∀ i j : N M, i < lo l → j < lo l → i ≠ j → lab l i = lab l j →
      ∃ k : N M, k < lo (IU4101LowerFamilyPlacement.word l i) ∧
        k < lo (IU4101LowerFamilyPlacement.word l j) ∧
        symbolAt P B C E D s (look (IU4101LowerFamilyPlacement.word l i) k) ≠
          symbolAt P B C E D s (look (IU4101LowerFamilyPlacement.word l j) k))
    (hs : ∀ i : N M, i < lo h → sRank (look h i) = r)
    (hr : ∀ i : N M, i < lo h → rRank (look h i) = t)
    (high : ∀ i j : N M, i < lo h → j < lo h → i ≠ j →
      ¬ SemanticRecord P B C E D (look h i) (look h j)) :
    let a := preCandidate P T B C E D r t q l h
    ∃ n : N M, lo n = part ∧ bound < n ∧
      LogicalRecord P B C E D s r (realize P B C E D (vary a n)) ∧
      keyOf M (realize P B C E D (vary a n)) = n.v ∧
      parentPart (vary a n) = parentPart q ∧
      IU4102.succ (rank P.I (sRank a)) (rank P.I (rRank a)) ∧
      (∀ i : N M, i < lo l →
        bit tab' (actualPhysicalEdge P T B C E D a (lowerRow l b i) n r t) = IU823FO.bool (look b i)) ∧
      (∀ i : N M, i < lo h →
        bit tab' (actualPhysicalEdge P T B C E D a (upperRow h c i) n r t) = IU823FO.bool (look c i)) := by
  let q' := setMain q (completeTestWord P T B C E D r t h)
  let a := preCandidate P T B C E D r t q l h
  have as' : sRank q' = s := (set_main_exact _ _).1.trans qRank
  have tq : active P (sRank q') := as'.symm ▸ sa
  have low' := low
  have al := actual_lower_family_separation (T:=T) (B:=B) (C:=C) (E:=E) (D:=D) tq l
    (by simpa only [as'] using low')
  have ht : ∀ k, Hits (completeTestWord P T B C E D r t h) k → Hits (physicalWord P a) k :=
    fun k p => upper_tests_in_candidate P T B C E D r t q l h p
  have high' (i j : N M) (hI : i < lo h) (hJ : j < lo h) (ne : i ≠ j) :
      restriction P T B C E D (withTests (look h i) (physicalWord P a)) ≠
        restriction P T B C E D (withTests (look h j) (physicalWord P a)) :=
    fun e => high i j hI hJ ne (physical_upper_reflects diagram tw lad ha dx ra ta rt pZ hI hJ
      (hs i hI) (hs j hJ) (hr i hI) (hr j hJ) ht e)
  have sr' : r ≠ t := by
    intro e
    have g := IU4103.succMem rt
    rw [e] at g
    exact IU4101.irref P.H _ g
  have sep := mixed_rows_separated T B C E D a l h b c al.2 high'
  obtain ⟨n,pn,bn,mn,kn,pa,rd⟩ := actual_successor_candidate lookup T B C E D a
    (requests l h b c) part bound r t sr' al.1 sep
  have eP : parentPart a = parentPart q :=
    (set_triples_read q' _).2.2.2.1.trans (set_main_exact q _).2.2.2.1
  have as0 : sRank a = s := (set_triples_read q' _).1.trans as'
  have ar0 : rRank a = r := (set_triples_read q' _).2.1.trans ((set_main_exact q _).2.1.trans qNewRank)
  rw [as0,ar0] at mn
  have ad : IU4102.succ (rank P.I (sRank a)) (rank P.I (rRank a)) := by rwa [as0,ar0]
  refine ⟨n,pn,bn,mn,kn,pa.trans eP,ad,fun i hI => ?_,fun i hI => ?_⟩
  · have iw : i < lo (requests l h b c) := (request_len l h b c).symm ▸ tll hI (leP _ _)
    have v := rd i iw
    rw [reads_left l h b c hI] at v
    simpa only [expected,lowerRow,hi_cp] using v
  · have iw : plus (lo l) i < lo (requests l h b c) := (request_len l h b c).symm ▸ plus_strict_right _ hI
    have v := rd (plus (lo l) i) iw
    rw [reads_right l h b c hI] at v
    simpa only [expected,upperRow,hi_cp] using v

end IU4101MixedPhysicalPlacement
