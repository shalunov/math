import IU4101OrdinalWords

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries
open IU4101MarkerOwnership IU4101OrdinalWords IU4101RawPayload IU4101AllRankNOR IU4101NumericBorel
open IU4101UniformRankEquations IU4102.Native Classical
noncomputable section
namespace IU4101FirstAlphabetBorel
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 57000000
set_option maxRecDepth 14300
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def wordA (P : RawPlan M) (q : N M) := normName P (lo q) (lo (hi q))
def wordB (P : RawPlan M) (q : N M) := normName P (lo q) (hi (hi q))
def SameShape (P : RawPlan M) (q : N M) :=
  active P (lo q) ∧ pathValue (lo (wordA P q)) = pathValue (lo (wordB P q))
def BothDummy (P : RawPlan M) (q : N M) := hi (wordA P q) = 0 ∧ hi (wordB P q) = 0
def BothReal (P : RawPlan M) (q : N M) := hi (wordA P q) ≠ 0 ∧ hi (wordB P q) ≠ 0
def queryAt (P : RawPlan M) (q : N M) :=
  cp (origin (lo (wordA P q))) (cp (pred (hi (wordA P q))) (pred (hi (wordB P q))))

theorem wordA_code (P : RawPlan M) : MapCode (wordA P) :=
  fun d => norm_name_code P d.lo d.hi.lo
theorem wordB_code (P : RawPlan M) : MapCode (wordB P) :=
  fun d => norm_name_code P d.lo d.hi.hi

theorem same_shape_code (P : RawPlan M) : TestCode (SameShape P) :=
  fun d => (active_code P d.lo).and
    ((path_value_code (wordA_code P d).lo).eq (path_value_code (wordB_code P d).lo))

theorem both_dummy_code (P : RawPlan M) : TestCode (BothDummy P) :=
  fun d => ((wordA_code P d).hi.eq (Num.const 0)).and ((wordB_code P d).hi.eq (Num.const 0))

theorem both_real_code (P : RawPlan M) : TestCode (BothReal P) :=
  fun d => ((wordA_code P d).hi.eq (Num.const 0)).neg.and ((wordB_code P d).hi.eq (Num.const 0)).neg

theorem query_at_code (P : RawPlan M) : MapCode (queryAt P) :=
  fun d => (((wordA_code P d).lo).look (Num.const 0)).cp
    ((wordA_code P d).hi.pred.cp (wordB_code P d).hi.pred)

def AlphabetEq (P : RawPlan M) (B C E : M.obj) (D : M.obj) (q : N M) :=
  active P (lo q) ∧ symbolAt P B C E D (lo q) (lo (hi q)) =
    symbolAt P B C E D (lo q) (hi (hi q))

theorem shape_leaf {P : RawPlan M} {B C E D : M.obj} (q : N M) :
    AlphabetEq P B C E D q ↔ SameShape P q ∧
    leafValue P B C E D (lo (wordA P q)) (hi (wordA P q)) =
      leafValue P B C E D (lo (wordB P q)) (hi (wordB P q)) := by
  unfold AlphabetEq SameShape symbolAt fromName wordA wordB
  rw [IU4101ParentedValueBank.ordered_eq]
  exact and_assoc.symm

theorem leaf_spec {P : RawPlan M} {L C E Q W T G K A₀ M' B F' S Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) {D : M.obj} (dx : M.mem D P.X) {q : N M} (hs : SameShape P q) :
    (leafValue P B C E D (lo (wordA P q)) (hi (wordA P q)) =
      leafValue P B C E D (lo (wordB P q)) (hi (wordB P q))) ↔
    BothDummy P q ∨ BothReal P q ∧ query P B E D (queryAt P q) := by
  have ha' := normalized_legal hs.1 (lo (hi q))
  have hb' := normalized_legal hs.1 (hi (hi q))
  have equal : origin (lo (wordA P q)) = origin (lo (wordB P q)) :=
    equal_path_origin ha'.nonempty hb'.nonempty hs.2
  have aa : active P (origin (lo (wordA P q))) := origin_active ha'
  have code :
      query P B E D (queryAt P q) ↔ Eqv B E (rank P.I (origin (lo (wordA P q)))) D
        (pred (hi (wordA P q))) (pred (hi (wordB P q))) := by
    unfold queryAt query
    rw [lo_cp,hi_cp,lo_cp,hi_cp,and_iff_right aa]
  have e0 : (0 : N M).v ≠ (1 : N M).v := fun h => sn 0 (N.ext h.symm)
  by_cases ia : hi (wordA P q) = 0
  · by_cases ib : hi (wordB P q) = 0
    · simp [leafValue,ia,ib,BothDummy,BothReal]
    · simp [leafValue,ia,ib,BothDummy,BothReal,IU4101ParentedValueBank.ordered_eq,e0]
  · by_cases ib : hi (wordB P q) = 0
    · simp [leafValue,ia,ib,BothDummy,BothReal,IU4101ParentedValueBank.ordered_eq,Ne.symm e0]
    · simp [leafValue,ia,ib,BothDummy,BothReal,IU4101ParentedValueBank.ordered_eq]
      rw [←equal,code]
      exact class_eqv diagram tw lad ha (active_mem aa) dx _ _

/-- One same-original-basis founded circuit for equality of arbitrary
    numbered alphabet letters, including nested limit/successor markers. -/
theorem alphabet_eq_borel {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' S Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (AlphabetEq P B C₀ E) := by
  let eqv := (all_rank_original_eqv basis diagram tw lad ha).pull (query_at_code P)
  let q := (Presented.static P basis (both_dummy_code P)).or
    ((Presented.static P basis (both_real_code P)).and eqv)
  refine ((Presented.static P basis (same_shape_code P)).and q).congr (fun x dx i => ?_)
  apply Iff.trans _ (shape_leaf i).symm
  exact and_congr_right (fun s => (leaf_spec diagram tw lad ha dx s).symm)

def First (P : RawPlan M) (B C E D : M.obj) (q : N M) :=
  active P (lo q) ∧ ∀ i : N M, i < hi q →
    symbolAt P B C E D (lo q) (hi q) ≠ symbolAt P B C E D (lo q) i

/-- Uniform first appearances, not equality against a fixed finite roster. -/
theorem alphabet_first_borel {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' S Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (First P B C₀ E) := by
  let rel (q t : N M) := t = cp (lo q) (cp (hi q) (hi (hi t))) ∧ hi (hi t) < hi q
  have rcode : IU4101CircuitExtension.NumRel rel := fun dq dt =>
    (dt.eq (dq.lo.cp (dq.hi.cp dt.hi.hi))).and (dt.hi.hi.lt dq.hi)
  let negEarlier := (alphabet_eq_borel basis diagram tw lad ha).no_witness rcode
  let activeHere := Presented.static P basis (B:=fun q => active P (lo q)) (fun dq => active_code P dq.lo)
  refine (activeHere.and negEarlier).congr (fun D _ q => and_congr_right (fun h => ?_))
  constructor
  · intro no i lt eq
    apply no
    refine ⟨cp (lo q) (cp (hi q) i),?_,?_⟩
    · simpa [rel,hi_cp] using lt
    · simpa [AlphabetEq,lo_cp,hi_cp,h] using eq
  · rintro no ⟨t,⟨e,lt⟩,eq⟩
    have t' := eq
    rw [e] at t'
    exact no _ lt (by simpa only [AlphabetEq,lo_cp,hi_cp,h,true_and] using t')

end IU4101FirstAlphabetBorel
