import IU4101LimitEndpointPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101SuccessorRecords IU4101RawPayload IU4101LookupBank
open IU4101OrdinalAlphabet IU4101LimitMarkerDigits IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101OrdinalRecordRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def Valid (P : RawPlan M) (B C E D : M.obj) (s t : N M) :=
  Distinct P B C E D s (hi (hi t))

theorem valid_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {s t : Γ → N M}
    (d : V A D) (ds : Num A s) (dt : Num A t) :
    IU823FO.D A (fun x => Valid P B C E (D x) (s x) (t x)) :=
  distinct_code P B C E d ds dt.hi.hi

def First (P : RawPlan M) (B C E D : M.obj) (s r t : N M) :=
  Valid P B C E D s t ∧ ∀ j : N M, j < t → Valid P B C E D s j →
    recordAt P B C E D s r j ≠ recordAt P B C E D s r t

theorem first_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {s r t : Γ → N M}
    (d : V A D) (ds : Num A s) (dr : Num A r) (dt : Num A t) :
    IU823FO.D A (fun x => First P B C E (D x) (s x) (r x) (t x)) := by
  apply (valid_code P B C E d ds dt).and
  apply IU823FO.D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dt.up).imp ((valid_code P B C E d.up ds.up j).imp
    (((record_at_code P B C E d.up ds.up dr.up j).eq
      ((record_at_code P B C E d ds dr dt).up)).neg))

def firstIndices (P : RawPlan M) (B C E D : M.obj) (s r : N M) :=
  IU311Internal.cut M M.omega (fun t => First P B C E D s r (asN M t))

theorem first_indices_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {s r : Γ → N M}
    (d : V A D) (ds : Num A s) (dr : Num A r) :
    V A (fun x => firstIndices P B C E (D x) (s x) (r x)) :=
  IU311Internal.vCut (V.const _) (first_code P B C E d.up ds.up dr.up (Num.norm (V.last A)))

theorem first_indices_read (P : RawPlan M) (B C E D : M.obj) (s r t : N M) :
    M.mem t.v (firstIndices P B C E D s r) ↔ First P B C E D s r t := by
  have h := IU311Internal.mem_cut M.omega
    (first_code P B C E (V.const D) (Num.const s) (Num.const r) (Num.norm (V.root M))) t.v
  rwa [asN_v,and_iff_right t.ok] at h

theorem first_for_record {P : RawPlan M} {B C E D x : M.obj} {s r : N M}
    (hx : LogicalRecord P B C E D s r x) :
    ∃ t, First P B C E D s r t ∧ x = recordAt P B C E D s r t := by
  have hs : ∃ t, Valid P B C E D s t ∧ x = recordAt P B C E D s r t :=
    encoded_record.mp hx
  let j := Num.norm (V.root M)
  obtain ⟨t,⟨dt,eq⟩,least⟩ := TraceP.least_exists
    ((valid_code P B C E (V.const D) (Num.const s) j).and
      ((V.const x).eq (record_at_code P B C E (V.const D) (Num.const s) (Num.const r) j))) hs
  exact ⟨t,⟨dt,fun j lj v e => least j lj ⟨v,eq.trans e.symm⟩⟩,eq⟩

def blankCode (m : N M) := cp m (cp (cp 0 0) (cp 0 0))

theorem blank_valid (P : RawPlan M) (B C E D : M.obj) (s m : N M) :
    Valid P B C E D s (blankCode m) := by
  unfold Valid Distinct
  simp only [blankCode,hi_cp,lo_cp]
  intro i j hi _ _
  exact (lt0 i hi).elim

theorem first_indices_unbounded (P : RawPlan M) (B C E D : M.obj) (s r : N M) :
    IU4101InternalEnumeration.Unbounded (firstIndices P B C E D s r) := by
  intro b
  let n := S (stack (M:=M) lo b)
  let e := blankCode n
  have hx : LogicalRecord P B C E D s r (recordAt P B C E D s r e) :=
    encoded_record.mpr ⟨e,blank_valid P B C E D s n,rfl⟩
  obtain ⟨j,fj,ej⟩ := first_for_record hx
  have lj : lo j = n := by
    change recordAt P B C E D s r e = recordAt P B C E D s r j at ej
    have q := (op_inj ej).1
    exact (N.ext q).symm.trans (lo_cp _ _)
  refine ⟨j,?_,(first_indices_read P B C E D s r j).mpr fj⟩
  rcases IU823FO.total b j with h|lt
  · exact h
  · have bd := stack_traces_bound (f:=lo) (graph_exists (Num.norm (V.root M)).lo) lt
    rw [lj] at bd
    exact ((nlt bd) (next _)).elim

def rankedRecord (P : RawPlan M) (B C E D : M.obj) (s r j : N M) :=
  recordAt P B C E D s r (IU4101InternalEnumeration.enum (firstIndices P B C E D s r) j)

theorem ranked_record_code (P : RawPlan M) (B C E : M.obj) {D : Γ → M.obj} {s r j : Γ → N M}
    (d : V A D) (ds : Num A s) (dr : Num A r) (dj : Num A j) :
    V A (fun x => rankedRecord P B C E (D x) (s x) (r x) (j x)) :=
  record_at_code P B C E d ds dr (IU4101InternalEnumeration.enum_code
    (first_indices_code P B C E d ds dr) dj)

theorem ranked_record_valid (P : RawPlan M) (B C E D : M.obj) (s r j : N M) :
    LogicalRecord P B C E D s r (rankedRecord P B C E D s r j) := by
  let t := IU4101InternalEnumeration.enum (firstIndices P B C E D s r) j
  have ht := (first_indices_read P B C E D s r t).mp
    (IU4101InternalEnumeration.enum_mem (first_indices_unbounded P B C E D s r) j)
  exact encoded_record.mpr ⟨t,ht.1,rfl⟩

theorem ranked_record_onto {P : RawPlan M} {B C E D x : M.obj} {s r : N M}
    (hx : LogicalRecord P B C E D s r x) :
    ∃ j, rankedRecord P B C E D s r j = x := by
  obtain ⟨t,ft,et⟩ := first_for_record hx
  obtain ⟨j,ej⟩ := IU4101InternalEnumeration.enum_onto (first_indices_unbounded P B C E D s r)
    ((first_indices_read P B C E D s r t).mpr ft)
  exact ⟨j,by rw [rankedRecord,ej,←et]⟩

theorem ranked_record_inj {P : RawPlan M} {B C E D : M.obj} {s r i j : N M}
    (e : rankedRecord P B C E D s r i = rankedRecord P B C E D s r j) : i = j := by
  let R := firstIndices P B C E D s r
  let a := IU4101InternalEnumeration.enum R i
  let b := IU4101InternalEnumeration.enum R j
  have hb := first_indices_unbounded P B C E D s r
  have fa := (first_indices_read P B C E D s r a).mp (IU4101InternalEnumeration.enum_mem hb i)
  have fb := (first_indices_read P B C E D s r b).mp (IU4101InternalEnumeration.enum_mem hb j)
  have eq : a = b := by
    rcases IU823FO.total a b with (same|lt)|lt
    · exact same
    · exact (fb.2 a lt fa.1 e).elim
    · exact (fa.2 b lt fb.1 e.symm).elim
  exact IU4101InternalEnumeration.enum_injective hb eq

/-- Actual bijective old-model omega enumeration of the full typed
ordinal successor record fiber. Parent indexing is separate: this
same enumeration is used inside each exact prescribed parent fiber. -/
theorem actual_record_fiber (P : RawPlan M) (B C E D : M.obj) (s r : N M) :
    ∃ f, IU4102.graph f (IU4102.el M.omega) (LogicalRecord P B C E D s r) ∧
      IU4101.onto f (LogicalRecord P B C E D s r) ∧ IU4101.inj f ∧
      ∀ j : N M, IU4102.val f j.v (rankedRecord P B C E D s r j) := by
  obtain ⟨gf,eval⟩ := built_graph M.omega (ranked_record_code P B C E
    (V.const D) (Num.const s) (Num.const r) (Num.norm (V.root M)))
    (fun j _ => ranked_record_valid P B C E D s r (asN M j))
  have readJ (j : N M) := (eval j.v _).mpr ⟨j.ok,by rw [asN_v j]⟩
  refine ⟨_,gf,?_,?_,readJ⟩
  · intro x xh
    obtain ⟨j,e⟩ := ranked_record_onto xh
    exact ⟨j.v,e ▸ readJ j⟩
  · intro a b x pa pb
    obtain ⟨aω,ea⟩ := (eval a x).mp pa
    obtain ⟨bω,eb⟩ := (eval b x).mp pb
    let i : N M := ⟨a,aω⟩
    let j : N M := ⟨b,bω⟩
    rw [show asN M a = i from asN_v i] at ea
    rw [show asN M b = j from asN_v j] at eb
    exact congrArg N.v (ranked_record_inj (ea.symm.trans eb))

end IU4101OrdinalRecordRoster
