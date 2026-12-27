import LiteralSuccessor16410

/-! A positive witness for the hierarchy on an initial segment.
The witness graph has a definable total evaluation. The comparison uses
the model's own separation and foundation even for nonstandard indices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}

variable {i j y' : M.obj}

def Entry (M : ZFCModel.{0}) (D : M.obj → Prop) (f j B : M.obj) :=
  ∃ A, D A ∧ A=M.ev f j ∧ StepCert M D A B

def RowCert (M : ZFCModel.{0}) (D : M.obj → Prop) (f i y : M.obj) :=
  (∀ j, M.mem j i → ∃ B, D B ∧ Entry M D f j B ∧ M.sub B y) ∧
  (∀ x, M.mem x y → ∃ j, M.mem j i ∧ ∃ B, D B ∧ Entry M D f j B ∧ M.mem x B)

def Cert (M : ZFCModel.{0}) (D : M.obj → Prop) (i y : M.obj) :=
  M.Ordinal i ∧ ∃ f, D f ∧ RowCert M D f i y ∧
    ∀ j, M.mem j i → ∃ z, D z ∧ z=M.ev f j ∧ RowCert M D f j z

theorem U.entry (f j B : Nat) : U (fun M D s => Entry M D (s f) (s j) (s B)) := by
  unfold Entry;apply U.some;apply U.both;apply U.ev;apply U.stepCert

theorem U.rowCert (f i y : Nat) : U (fun M D s => RowCert M D (s f) (s i) (s y)) := by
  unfold RowCert
  apply U.both
  · apply U.allIn;apply U.some;apply U.both;apply U.entry;apply U.sub
  apply U.allIn;apply U.exIn;apply U.some;apply U.both;apply U.entry;apply U.mem

theorem U.cert (i y : Nat) : U (fun M D s => Cert M D (s i) (s y)) := by
  unfold Cert
  apply U.both; apply U.ord
  apply U.some;apply U.both; apply U.rowCert
  apply U.allIn;apply U.some;apply U.both;apply U.ev;apply U.rowCert

theorem entry_eq (e : Entry M D f j B) : B=nextLevel M (M.ev f j) := by
  obtain ⟨_,_,rfl,c⟩ := e
  exact step_read c

theorem row_eq (o : M.Ordinal i) (p : RowCert M D f i y)
    (b : ∀ j, M.mem j i → M.ev f j=L M j) : y=L M i := by
  apply M.laws.ext
  intro x;rw [mem_L o]
  constructor
  · intro h
    obtain ⟨j,m,B,_,e,u⟩ := p.2 x h
    rw [entry_eq e,b j m] at u
    exact ⟨j,m,u⟩
  rintro ⟨j,m,h⟩
  obtain ⟨B,_,e,u⟩ := p.1 j m
  rw [entry_eq e,b j m] at u
  exact u _ h

theorem cert_read (p : Cert M D i y) : M.Ordinal i ∧ y=L M i := by
  obtain ⟨o,f,_,e,u⟩ := p
  refine ⟨o,row_eq o e ?_⟩
  refine induct (fun j => M.ev f j=L M j)
    (DP.eq ((DF.const _ _).ev (DF.input _)) (L_df (DF.input _))) o.1 ?_
  intro j hj ih
  obtain ⟨_,_,rfl,v⟩ := u _ hj
  exact row_eq (ord_mem o hj) v ih

theorem row_class (o : M.Ordinal i) (b : ∀ j, M.mem j i → M.ev f j=L M j) :
    RowCert M (InL M) f i (L M i) := by
  have e (j) (m : M.mem j i) : Entry M (InL M) f j (nextLevel M (L M j)) :=
    ⟨_,inL_level (ord_mem o m),(b _ m).symm,step_class (inL_level (ord_mem o m))⟩
  constructor
  · exact fun j m => ⟨_,next_class (inL_level (ord_mem o m)),e _ m,
      fun _ v => (mem_L o _).mpr ⟨_,m,v⟩⟩
  intro x h
  obtain ⟨j,m,v⟩ := (mem_L o _).mp h
  exact ⟨_,m,_,next_class (inL_level (ord_mem o m)),e _ m,v⟩
end Readback
end IU16410.Construct
