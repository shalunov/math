import IU4102ExtraGuardPool
import IU4101FusionAssembly
import IU4101BottomExtension

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101CanonicalRawPoint
open IU4101RectangleGuard IU4101LookupPoolAlignment IU4101AlignedCore IU4101DualSuccessorPlacement
open IU4101BottomBoard IU4101BottomRecords IU4101CanonicalBottomBank IU4101ZeroPrefix
open IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4102ExtraGuard
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 16000000
set_option maxRecDepth 13000

theorem actual_aligned_row_bank (P : RawPlan M) {C B z G c D T : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G) (core : IU4101.Core M.omega P.X B D)
    (extra : TupleTests M T) :
    ∃ U Q p K, RowBank P B z G c D U Q ∧ IU311Internal.Raw M (Aligned p) K ∧
      (∀ m : N M, PoolLocated (Aligned p) (lo m) m) ∧
      IU311Internal.RawGoodSections M M.omega Q (Aligned p) ∧ GuardedPool M T (Aligned p) := by
  obtain ⟨U,Q,bank⟩ := actual_row_bank P basis za zv chart dense core
  obtain ⟨p,K,raw,sections,guard⟩ := guarded_pool bank.tests extra
  obtain ⟨aligned,located⟩ := aligned_raw raw
  exact ⟨U,Q,p,K,bank,aligned,located,aligned_good_sections sections,guard.aligned⟩

/-- A payload is the Cantor real literally read from an original rank-zero
graph in the output diagram. -/
def BottomPayload (z y x : M.obj) : Prop :=
  ∃ v, RosterRange z y v ∧ x = (IU4101ProductRows.zeroEncode v).v

/-- The entries of one tuple may come from different input diagrams and
different outputs. Only the actual reals must be distinct. -/
def PayloadGuard (z F T : M.obj) : Prop :=
  ∀ (n : N M) (x : M.obj), IU311Internal.On M n.v x → IU311Internal.Injects M n.v x →
    (∀ i, M.mem i n.v → ∃ d y, IU4102.val F d y ∧ BottomPayload z y (read M x i)) →
    IU311Internal.Pass M (read M T n.v) x

variable (s : Setting M) (h : Batch M) {D₀ T : M.obj}

theorem prepared_payload (act : Actual s h D₀) (d x : M.obj) :
    BottomPayload s.z (prepared (bookOf s h) d) x ↔ PrintedRecord (Aligned h.p) s.z d x := by
  let board := canonicalBoard (Aligned h.p) s.z d
  have get (i : N M) :
      read M (read M (prepared (bookOf s h) d) s.z) i.v = bottomDatum board i :=
    bottom_read act.raw h.table s.trees s.zero s.allocation s.za i
  have code (i : N M) :
      (IU4101ProductRows.zeroEncode (bottomDatum board i)).v = read M board (S i).v := by
    have hit : M.mem (read M board (S i).v) (IU311Internal.Cantor M) :=
      (canonical_board_exact act.raw).1.2 _ (S i).ok
    obtain ⟨r,hr⟩ := (IU311Internal.real_iff _ _).mp hit
    rw [bottomDatum,encode_bottom_datum,hr,view_eq]
  have cover : PrintedRecord (Aligned h.p) s.z d x ↔ ∃ j : N M, read M board (S j).v = x :=
    (output_range _ _ _ _).symm.trans (payload_coverage act.raw x)
  rw [cover]
  constructor
  · rintro ⟨v,⟨i,rfl⟩,e⟩
    exact ⟨i,by rw [e,get,code]⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,⟨i,rfl⟩,by rw [get,code]⟩

theorem prepared_guard (act : Actual s h D₀) (guard : GuardedPool M T (Aligned h.p)) :
    PayloadGuard s.z h.F T := by
  intro n x on inj entries
  apply guard n x on inj
  intro i hi
  obtain ⟨d,y,dy,pay⟩ := entries i hi
  rw [((act.reads d y).mp dy).2] at pay
  exact IU4101BottomExtension.printed_pool ((prepared_payload s h act d _).mp pay)

theorem make_batch (core : IU4101.Core M.omega s.P.X s.R D₀) (extra : TupleTests M T) :
    ∃ h : Batch M, Actual s h D₀ ∧ GuardedPool M T (Aligned h.p) ∧ PayloadGuard s.z h.F T := by
  obtain ⟨U,V,p,K,bank,raw,loc,sec,guard⟩ :=
    IU4102ExtraGuard.actual_aligned_row_bank s.P s.basis s.za s.zero s.chart s.dense core extra
  obtain ⟨table,lookup⟩ := shared_lookup_exists M
  obtain ⟨F,g,f⟩ := actual_canonical_point (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E)
    raw table s.trees s.zero s.allocation
  let h : Batch M := ⟨U,V,p,K,table,F⟩
  have act : Actual s h D₀ := ⟨bank,raw,loc,sec,lookup,g,f⟩
  exact ⟨h,act,guard,prepared_guard s h act guard⟩

#print axioms IU4102ExtraGuard.actual_aligned_row_bank
#print axioms prepared_payload
#print axioms prepared_guard
#print axioms IU4102ExtraGuard.make_batch
end IU4102ExtraGuard
