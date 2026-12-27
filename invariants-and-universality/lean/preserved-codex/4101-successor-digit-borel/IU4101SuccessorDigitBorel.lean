import IU4101SuccessorDigits
import IU4101FirstAlphabetBorel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101LimitActualDigits IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload IU4101LimitLocation
open IU4101ActualSuccessorNOR IU4101UniformRankEquations IU4101UniformRawLeaf IU4101NumericBorel
open IU4101SuccessorDigits IU4101FirstAlphabetBorel IU4102.Native Classical
noncomputable section
namespace IU4101SuccessorDigitBorel
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 65000000
set_option maxRecDepth 15500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def lower (q : N M) := lo q
def upper (q : N M) := lo (hi q)
def vertex (q : N M) := lo (hi (hi q))
def name (q : N M) := hi (hi (hi q))

def Good (P : RawPlan M) (q : N M) :=
  active P (lower q) ∧ active P (upper q) ∧ IU4102.succ (rank P.I (lower q)) (rank P.I (upper q))

theorem good_code (P : RawPlan M) : TestCode (Good P) := fun dq =>
  (active_code P dq.lo).and ((active_code P dq.hi.lo).and
    (succ_code (rank_code (V.const P.I) dq.lo) (rank_code (V.const P.I) dq.hi.lo)))

def Member (P : RawPlan M) (B C E D : M.obj) (q : N M) :=
  MemberRead P B C E D (lower q) (upper q) (vertex q) (symbolAt P B C E D (lower q) (name q))

def Parent (P : RawPlan M) (T B C E D : M.obj) (q : N M) :=
  ParentRead P B C E D (plane P T (upper q)) (lower q) (vertex q) (symbolAt P B C E D (lower q) (name q))

theorem member_borel {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' S Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (fun D q => Good P q ∧ Member P B C₀ E D q) := by
  obtain ⟨rawF,raw,rd⟩ := all_raw_leaves P basis
  let rawIn (v : N M) := cp (upper (lo v)) (cp (vertex (lo v)) (cp (hi v) 0))
  have rc : MapCode rawIn := fun d => d.lo.hi.lo.cp (d.lo.hi.hi.lo.cp (d.hi.cp (Num.const 0)))
  let sameIn (v : N M) := cp (lower (lo v)) (cp (name (lo v)) (actualName (lower (lo v)) (hi v)))
  have sc : MapCode sameIn := fun d =>
    d.lo.lo.cp (d.lo.hi.hi.hi.cp (actual_name_code d.lo.lo d.hi))
  let hit := (raw.pull rc).and ((alphabet_eq_borel basis diagram tw lad ha).pull sc)
  let choose := hit.exists_where (Rel:=fun q z => z = cp q (hi z)) (fun d t => t.eq (d.cp t.hi))
  refine ((Presented.static P basis (good_code P)).and choose).congr (fun D dx q => and_congr_right (fun h => ?_))
  have ff (k : N M) : rawF D (rawIn (cp q k)) ↔ M.mem k.v (rawPath (rank P.I (upper q)) D (vertex q)) := by
    have iq : IU4102.val P.I (rank P.I (upper q)) (lo (rawIn (cp q k))).v := by
      simpa only [rawIn,lo_cp,active] using h.2.1
    have a := rd D dx (rawIn (cp q k)) _ iq
    simp only [rawIn,lo_cp,hi_cp] at a
    simpa only [rawIn,lo_cp,hi_cp] using a.trans (succ_mask (active_mem h.2.1) h.2.2 dx (vertex q) k)
  have cc (k : N M) : AlphabetEq P B C₀ E D (sameIn (cp q k)) ↔
      symbolAt P B C₀ E D (lower q) (name q) = ActualRoot P B C₀ E D (lower q) k := by
    simp only [sameIn,AlphabetEq,lo_cp,hi_cp,h.1,true_and,actual_root_of_name h.1]
  change (∃ z, z = cp q (hi z) ∧ rawF D (rawIn z) ∧ AlphabetEq P B C₀ E D (sameIn z)) ↔ Member P B C₀ E D q
  constructor
  · rintro ⟨z,e,any,eq⟩
    let k := hi z
    rw [e] at any eq
    exact ⟨k,(ff k).mp any,(cc k).mp eq⟩
  · rintro ⟨k,km,eq⟩
    exact ⟨cp q k,by simp only [hi_cp],(ff k).mpr km,(cc k).mpr eq⟩

def parentCandidate (P : RawPlan M) (T : M.obj) (z : N M) :=
  active P (lo (hi z)) ∧ ParentCoord (plane P T (upper (lo z))) (vertex (lo z)).v
      (rank P.I (lo (hi z))) (hi (hi z)).v

theorem parent_candidate_code (P : RawPlan M) (T : M.obj) : TestCode (parentCandidate P T) :=
  fun d => (active_code P d.hi.lo).and (phys_parent_code (plane_code P T d.lo.hi.lo)
    d.lo.hi.hi.lo.v (rank_code (V.const P.I) d.hi.lo) d.hi.hi.v)

def parentName (P : RawPlan M) (z : N M) :=
  cp (lower (lo z)) (cp (name (lo z))
    (liftName P (lo (hi z)) (lower (lo z)) (actualName (lo (hi z)) (hi (hi z)))))

theorem parent_name_code (P : RawPlan M) : MapCode (parentName P) := fun d =>
  d.lo.lo.cp (d.lo.hi.hi.hi.cp (lift_name_code P d.hi.lo d.lo.lo (actual_name_code d.hi.lo d.hi.hi)))

theorem parent_borel {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' S Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (fun D q => Good P q ∧ Parent P T B C₀ E D q) := by
  let yes := (Presented.static P basis (parent_candidate_code P T)).and
    ((alphabet_eq_borel basis diagram tw lad ha).pull (parent_name_code P))
  let choose := yes.exists_where (Rel:=fun q z => z = cp q (cp (lo (hi z)) (hi (hi z))))
    (fun q t => t.eq (q.cp (t.hi.lo.cp t.hi.hi)))
  refine ((Presented.static P basis (good_code P)).and choose).congr
    (fun D dx q => and_congr_right (fun h => ?_))
  have cc (u i : N M) : AlphabetEq P B C₀ E D (parentName P (cp q (cp u i))) ↔
      symbolAt P B C₀ E D (lower q) (name q) =
        liftAt P B C₀ E D u (lower q) (actualName u i) := by
    simp only [parentName,AlphabetEq,lo_cp,hi_cp,h.1,true_and,liftAt]
  change (∃ z, z = cp q (cp (lo (hi z)) (hi (hi z))) ∧ parentCandidate P T z ∧ AlphabetEq P B C₀ E D (parentName P z)) ↔ Parent P T B C₀ E D q
  constructor
  · rintro ⟨z,e,addr,eq⟩
    let u := lo (hi z)
    let i := hi (hi z)
    rw [e] at addr eq
    have q' : active P u ∧ ParentCoord (plane P T (upper q)) (vertex q).v (rank P.I u) i.v := by
      simpa only [parentCandidate,lo_cp,hi_cp] using addr
    exact ⟨u,i,q'.1,q'.2,(cc u i).mp eq⟩
  · rintro ⟨u,i,a,p,e⟩
    exact ⟨cp q (cp u i),by simp only [hi_cp,lo_cp],by simpa only [parentCandidate,lo_cp,hi_cp] using And.intro a p,
      (cc u i).mpr e⟩


def ValueTest (P : RawPlan M) (T B C E D : M.obj) (z : N M) :=
  let q := lo z
  Good P q ∧ actualRho P B C E D (plane P T (upper q)) (lower q) (upper q) (vertex q)
    (symbolAt P B C E D (lower q) (name q)) = hi z

/-- Literal original-basis Borel digit at every true original
    successor, not only an FO-definable numerical predicate. -/
theorem actual_rho_borel {P : RawPlan M} {C R L C₀ E Q W T A₀ G K M' B F' S Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' S Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (ValueTest P T B C₀ E) := by
  let sc (n : N M) := Presented.static P basis (B:=fun x => hi x = n) (fun dq => dq.hi.eq (Num.const n))
  let mb := (member_borel basis diagram tw lad ha).pull (fun d => d.lo)
  let pb := (parent_borel basis diagram tw lad ha).pull (fun d => d.lo)
  let c00 := ((sc 0).and mb.neg).and pb.neg
  let c01 := ((sc 1).and mb.neg).and pb
  let c10 := ((sc (IU823FO.S 1)).and mb).and pb.neg
  let c11 := ((sc (IU823FO.S (IU823FO.S 1))).and mb).and pb
  let good := Presented.static P basis (B:=fun x => Good P (lo x)) (fun dq => good_code P dq.lo)
  refine (good.and (c00.or (c01.or (c10.or c11)))).congr (fun D _ z => and_congr_right (fun go => ?_))
  let q := lo z
  change (((hi z = 0 ∧ ¬(Good P q ∧ Member P B C₀ E D q)) ∧ ¬(Good P q ∧ Parent P T B C₀ E D q)) ∨
    (((hi z = 1 ∧ ¬(Good P q ∧ Member P B C₀ E D q)) ∧ (Good P q ∧ Parent P T B C₀ E D q)) ∨
    (((hi z = IU823FO.S 1 ∧ (Good P q ∧ Member P B C₀ E D q)) ∧ ¬(Good P q ∧ Parent P T B C₀ E D q)) ∨
    ((hi z = IU823FO.S (IU823FO.S 1) ∧ (Good P q ∧ Member P B C₀ E D q)) ∧ (Good P q ∧ Parent P T B C₀ E D q))))) ↔
    rhoBits (M:=M) (Member P B C₀ E D q) (Parent P T B C₀ E D q) = hi z
  have inGood : Good P q := go
  by_cases a : Member P B C₀ E D q <;> by_cases b : Parent P T B C₀ E D q <;>
    simp_all [rhoBits,eq_comm]
end IU4101SuccessorDigitBorel
