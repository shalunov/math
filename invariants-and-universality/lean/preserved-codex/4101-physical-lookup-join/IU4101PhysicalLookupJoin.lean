import IU4101PhysicalLabelWord
import IU4101RankLabelledDemands

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101RawPayload IU4101NumericBorel IU4101LookupBank
open IU4101FiniteRenderBorel IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction
open IU4101PhysicalInteger IU4101PhysicalLabelWord IU4101RankLabelledDemands Classical
noncomputable section
namespace IU4101PhysicalLookupJoin
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 16000

/-- Change the test word of the existing rank-decorated record, without
changing anything in the record or its proper parent. -/
def withTests (q w : N M) :=
  cp (sRank q) (cp (rRank q) (cp w (IU4101RenderedRestrictionWords.datum q)))

theorem with_tests_code {q w : Γ → N M} (d : Num A q) (v : Num A w) :
    Num A (fun x => withTests (q x) (w x)) :=
  d.lo.cp (d.hi.lo.cp (v.cp d.hi.hi.hi))

theorem tests_commute (q w m : N M) :
    withTests (vary q m) w = vary (withTests q w) m := by
  simp only [withTests,vary,sRank,rRank,tests,IU4101RenderedRestrictionWords.datum,parentPart,recordPart,
    lo_cp,hi_cp]

/-- A lower request supplies the actual old label/word pair (which can
be bottom, successor, or limit). An upper request supplies the old
successor physical packet. Both supply one desired bit. -/
def compileRow (P : RawPlan M) (T B C E D : M.obj) (q z : N M) :=
  let body := observed z
  let h := if side z = 0 then cp (lo body) (hi (restriction P T B C E D (withTests q (hi body))))
    else cp (hi (physicalLabel q)) (restriction P T B C E D (withTests body (physicalWord P q)))
  cp (side z) (cp h (hi (hi z)))

theorem compile_row_code (P : RawPlan M) (T B C E : M.obj) {D : Γ → M.obj} (dD : V A D)
    {q z : Γ → N M} (dq : Num A q) (dz : Num A z) :
    Num A (fun x => compileRow P T B C E (D x) (q x) (z x)) :=
  let b := dz.hi.lo
  let p := b.lo.cp (restriction_code P T B C E dD (with_tests_code dq b.hi)).hi
  let v := (label_code dq).hi.cp
    (restriction_code P T B C E dD (with_tests_code b (word_code P dq)))
  dz.lo.cp ((Num.cond (dz.lo.eq (Num.const 0)) p v).cp dz.hi.hi)

def actualPhysicalEdge (P : RawPlan M) (T B C E D : M.obj) (q z n r s : N M) :=
  let body := observed z
  if side z = 0 then edgeWord r (lo body)
    (restriction P T B C E D (withTests (vary q n) (hi body)))
  else edgeWord s (physicalLabel (vary q n))
    (restriction P T B C E D (withTests body (physicalWord P (vary q n))))

theorem compiled_edge (P : RawPlan M) (T B C E D : M.obj) (q z n r s : N M) :
    actualEdge n r s (compileRow P T B C E D q z) = actualPhysicalEdge P T B C E D q z n r s := by
  by_cases h : side z = 0
  · simp only [actualEdge,actualPhysicalEdge,compileRow,side,observed,lo_cp,hi_cp] at h ⊢
    simp only [h,ite_true,lo_cp,hi_cp,tests_commute,restriction_vary]
  · simp only [actualEdge,actualPhysicalEdge,compileRow,side,observed,lo_cp,hi_cp] at h ⊢
    simp only [h,ite_false,lo_cp,hi_cp,label_vary,word_vary]

theorem compiled_expected (P : RawPlan M) (T B C E D : M.obj) (q z : N M) :
    expected (compileRow P T B C E D q z) = expected z := by
  simp only [expected,compileRow,hi_cp]

def physicalDemands (P : RawPlan M) (T B C E D : M.obj) (q w : N M) :=
  tab (lo w) (fun i => compileRow P T B C E D q (look w i))

theorem physical_demands_read (P : RawPlan M) (T B C E D : M.obj) (q w : N M)
    {i : N M} (h : i < lo w) :
    look (physicalDemands P T B C E D q w) i = compileRow P T B C E D q (look w i) :=
  look_tab (a:=fun j => compileRow P T B C E D q (look w j)) (graph_exists (compile_row_code P T B C E (V.const D) (Num.const q)
    ((Num.const w).look (Num.norm (V.root M))))) h

/-- The original actual lookup bit at a successor vertex realizes
every separated internally finite roster of physical requested bits.
The separation is on the visibly emitted record data, not on unknown
table values or chosen indices. The lookup T and the renderer's structural plane Tobj are both fixed
before the new integer is chosen. -/
theorem fixed_physical_lookup {P : RawPlan M} {T : Real M} (ht : IU4101DualSuccessorPlacement.UniformLookup T)
    (Tobj B C E D : M.obj) (q w part b r s : N M) (rs : r ≠ s)
    (sep : Separated (physicalDemands P Tobj B C E D q w)) :
    ∃ n : N M, lo n = part ∧ b < n ∧
      ∀ i : N M, i < lo w → bit T (actualPhysicalEdge P Tobj B C E D q (look w i) n r s) =
        expected (look w i) := by
  let f := physicalDemands P Tobj B C E D q w
  let v := demands r s f
  have d := actual_demands_distinct rs sep
  obtain ⟨n,hpart,hb,h⟩ := ht v part b d.1 d.2
  refine ⟨n,hpart,hb,fun i hi => ?_⟩
  have fi : i < lo f := (show lo f = lo w from lo_tab _ _).symm ▸ hi
  have vi : i < lo v := (show lo v = lo f from lo_tab _ _).symm ▸ fi
  have rd := h i vi
  rw [address,pattern,desired,demands_read fi,lo_cp,hi_cp,evaluated_template,
    physical_demands_read P Tobj B C E D q w hi,compiled_edge] at rd
  exact rd.trans (compiled_expected P Tobj B C E D q (look w i))

end IU4101PhysicalLookupJoin
