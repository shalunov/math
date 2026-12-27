import LevelWitness16410

/-! Level witnesses in the constructible class before choosing any
well-order or specifying the fixed inner alephs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}

variable {i j : M.obj}

theorem cert_step (o : M.Ordinal i)
    (ih : ∀ j, M.mem j i → Cert M (InL M) j (L M j)) :
    Cert M (InL M) i (L M i) := by
  obtain ⟨g,m,v⟩ := M.func i (L M i) (L M) (L_df (DF.input M)) (fun _ => L_mem o)
  have graph (x) : M.mem x g ↔ ∃ j, M.mem j i ∧ x=M.ordered j (L M j) := by
    constructor
    · intro h
      obtain ⟨j,b,e⟩ := m.1 x h
      exact ⟨j,b,e.trans (congrArg (M.ordered j) ((ev_map m b).symm.trans (v j b)))⟩
    rintro ⟨j,b,rfl⟩
    rw [← v j b,ev_map m b]
    exact (m.2 j b).2
  have closed (x) (hx : M.mem x g) : InL M x := by
    obtain ⟨j,b,rfl⟩ := (graph x).mp hx
    have h := inL_ordinal (ord_mem o b)
    exact inL_pair (inL_pair h h) (inL_pair h (inL_level (ord_mem o b)))
  have test : U (fun M D s => ∃ j, M.mem j (s 1) ∧ ∃ y, D y ∧
      Cert M D j y ∧ s 0=M.ordered j y) := by
    apply U.exIn;apply U.some;apply U.both;apply U.cert;apply U.ordered
  have inside : InL M g := by
    apply Small.set_by_test closed (test.test M) (fun _ => ⟨_,inL_ordinal o⟩)
    intro x; rw [graph]
    constructor
    · rintro ⟨j,h,e⟩
      exact ⟨j,h,_,inL_level (ord_mem o h),ih j h,e⟩
    rintro ⟨j,h,y,_,c,e⟩
    exact ⟨j,h,e.trans (congrArg (M.ordered j) (cert_read c).2)⟩
  refine ⟨o,g,inside,row_class o v,fun j h => ⟨_,inL_level (ord_mem o h),(v j h).symm,?_⟩⟩
  exact row_class (ord_mem o h) fun k m => v k (o.1 _ h _ m)

theorem cert_df (M : ZFCModel.{0}) :
    DP (singleC M) (fun i => M.Ordinal i → Cert M (InL M) i (L M i)) := by
  obtain ⟨p,d⟩ := U.cert 0 1
  let e := fun j : M.obj => push j (fun _ => L M j)
  have df : ∀ k, DF (singleC M) (fun j => e j k) := by
    rintro (_|k)
    · exact DF.input M
    exact L_df (DF.input M)
  apply ((ord_df (DF.input M)).imp (sat_df p df)).congr
  intro j;apply imp_congr_right;intro o
  exact (truthL M (e j) p).symm.trans (d M _ (universeL M) (e j) (by
    rintro (_|k)
    · exact inL_ordinal o
    exact inL_level o))

theorem cert_class (o : M.Ordinal i) : Cert M (InL M) i (L M i) := by
  apply cert_step o
  have a := induct _ (cert_df M) o.1 (fun _ _ u q =>
    cert_step q fun _ h => u _ h (ord_mem q h))
  exact fun j m => a j m (ord_mem o m)

theorem cert_class_iff (M : ZFCModel.{0}) (i y) :
    Cert M (InL M) i y ↔ M.Ordinal i ∧ y=L M i :=
  ⟨cert_read, fun ⟨o,e⟩ => e.symm ▸ cert_class o⟩
end Readback

theorem test_litL (M : ZFCModel.{0}) (i j : Nat) :
    Test M (fun s => M.Ordinal (s i).val ∧ (s j).val=L M (s i).val) :=
  ((Readback.U.cert i j).test M).congr fun _ => Readback.cert_class_iff _ _ _
end IU16410.Construct
