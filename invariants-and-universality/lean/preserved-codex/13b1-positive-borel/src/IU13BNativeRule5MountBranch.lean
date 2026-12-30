import IU13BNativePackedGameTree
import IU13BNativeRule5BranchGame

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel

namespace IU13B1.NativeProjection
def PackedLength (M : ZFCModel.{0}) (v n : M.obj) : Prop :=
  ∃ a b c d p, v = M.ordered a b ∧ a = M.ordered c d ∧ c = M.ordered n p

def VacuousNode (M : ZFCModel.{0}) (T L p : M.obj) : Prop :=
  ∃ v n a, p = M.ordered v (M.ordered n a) ∧ M.mem v T ∧ M.mem n M.omega ∧
    M.atPair L v n ∧ M.Map a n M.omega

end IU13B1.NativeProjection

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

def GStarBinaryClock (M : ZFCModel.{0}) (d : M.obj) : Prop :=
  M.Map d M.omega M.omega ∧ M.app d M.empty = M.empty ∧
    (∀ n, M.mem n M.omega →
      M.app d (M.succ n) = M.succ (M.succ (M.app d n))) ∧
    (∀ i j, M.mem i M.omega → M.mem j M.omega → M.mem i j →
      M.mem (M.succ (M.app d i)) (M.app d j)) ∧
    ∀ k, M.mem k M.omega → ∃ n, M.mem n M.omega ∧
      (k = M.app d n ∨ k = M.succ (M.app d n))

def RawPrefix (M : ZFCModel.{0}) (d n l r t : M.obj) : Prop :=
  M.Map t (M.app d n) M.two ∧
  ∀ i, M.mem i n →
    (M.app t (M.app d i) = M.one ↔ M.mem i l) ∧
    (M.app t (M.succ (M.app d i)) = M.one ↔ M.mem i r)

theorem actual_typed_raw_prefix {t n A : M.obj} (m : M.Map t M.omega A)
    (nw : M.mem n M.omega) : ∃ v, M.Map v n A ∧ M.sub v t := by
  obtain ⟨v,r⟩ := M.relate n A (M.env t) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel n A v (M.atPair t) at r
  obtain ⟨vm,_⟩ := r.map (by
    intro i hi
    have d := m.2 _ (M.omega_ord.1 _ nw _ hi)
    exact ⟨_,d.1,d.2,fun a _ ha => (map_at m ha).symm⟩)
  refine ⟨v,vm,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := vm.1 _ hp
  exact (r.2 _ _ hi (vm.2 _ hi).1).mp hp

theorem nested_typed_raw_prefix {t u v n m A : M.obj}
    (full : M.Map t M.omega A) (um : M.Map u n A) (vm : M.Map v m A)
    (ut : M.sub u t) (vt : M.sub v t) (nm : M.sub n m) :
    M.sub u v := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := um.1 _ hp
  have vt' := vt _ (vm.2 _ (nm _ hi)).2
  have eq := (map_at full (ut _ hp)).symm.trans (map_at full vt')
  exact eq.symm ▸ (vm.2 _ (nm _ hi)).2

/-- Take both finite restrictions at the same aligned stage. The bit
equivalences refer to the input register of the selected history. -/
theorem visible_restrictions
    {V : ZFCModel.{0}} {Clock m k n X xs x y branch : V.obj}
    (clk : GStarBinaryClock V Clock) (mw : V.mem m V.omega)
    (step : k = V.app Clock m) (kn : V.sub k n)
    (full : V.Map X V.omega V.two) (xm : V.Map xs n V.two) (vis : V.sub xs X)
    (read : ∀ j, V.mem j V.omega →
      (V.app X (V.app Clock j) = V.one ↔ V.mem j x) ∧
      (V.app X (V.succ (V.app Clock j)) = V.one ↔ V.mem j y))
    (bm : V.Map branch V.omega V.omega) :
    ∃ s t, V.Map s k V.two ∧ V.sub s xs ∧ V.Map t k V.omega ∧ V.sub t branch ∧
      ∀ j, V.mem j m →
        (V.app xs (V.app Clock j) = V.one ↔ V.mem j x) ∧
        (V.app xs (V.succ (V.app Clock j)) = V.one ↔ V.mem j y) := by
  have kw : V.mem k V.omega := step.symm ▸ (clk.1.2 _ mw).1
  obtain ⟨s,sm,sX⟩ := actual_typed_raw_prefix full kw
  obtain ⟨t,tm,tb⟩ := actual_typed_raw_prefix bm kw
  refine ⟨s,t,sm,nested_typed_raw_prefix full sm xm sX vis kn,tm,tb,?_⟩
  intro j jm
  have jw := V.omega_ord.1 _ mw _ jm
  have odd : V.mem (V.succ (V.app Clock j)) k := step.symm ▸ clk.2.2.2.1 _ _ jw mw jm
  have even := V.omega_ord.2.1 _ kw _ odd _ ((V.mem_succ _ _).mpr (.inr rfl))
  rw [← map_at full (vis _ (xm.2 _ (kn _ even)).2),
      ← map_at full (vis _ (xm.2 _ (kn _ odd)).2)]
  exact read _ jw

end IU13B1.NativeGstar

namespace IU13B1.RankClock.Rule5.HistoryMark

/-- These are definitional identifications with the attestations consumed
by the selected-history law. -/
theorem nominal_branch {V : ZFCModel.{0}} (κ T x y : V.obj) :
    IU13B1.NativeProjection.PackedGameBranch V κ T x y ↔ PackedGameBranch V κ T x y := Iff.rfl

theorem nominal_clock {V : ZFCModel.{0}} (D : V.obj) :
    IU13B1.NativeGstar.GStarBinaryClock V D ↔ GStarBinaryClock V D := Iff.rfl

theorem nominal_padded {V : ZFCModel.{0}} (T K p : V.obj) :
    IU13B1.NativeProjection.VacuousNode V T K p ↔ VacuousNode V T K p := Iff.rfl

theorem nominal_length {V : ZFCModel.{0}} (v n : V.obj) :
    IU13B1.NativeProjection.PackedLength V v n ↔ PackedLength V v n := Iff.rfl

theorem nominal_prefix {V : ZFCModel.{0}} (D n l r s : V.obj) :
    IU13B1.NativeGstar.RawPrefix V D n l r s ↔ RawPrefix V D n l r s := Iff.rfl

end IU13B1.RankClock.Rule5.HistoryMark
