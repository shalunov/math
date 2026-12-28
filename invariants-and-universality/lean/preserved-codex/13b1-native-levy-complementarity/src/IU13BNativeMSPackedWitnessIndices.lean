import IU13BNativeMSWindowSchedule
import IU13BNativeMSEligibleVisibleKeys

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

def WitnessIndexRead (M : ZFCModel.{0}) (F L z a j b : M.obj) :=
  ∃ n z' a' s, M.atPair L j n ∧ ExactBitPrefix M n z z' ∧ ExactBitPrefix M n a a' ∧
    WeakStageKey M s j n z' a' ∧ M.atPair F b s

theorem actual_witness_uses_indexed_finite_packed_stages {H K F z a L : M.obj}
    (fm : M.Map F M.omega K) (on : M.Onto F M.omega K)
    (k : ∀ s, M.mem s K ↔ WeakKeyEligible M H s M.omega)
    (lm : M.Map L M.omega M.omega)
    (width : ∀ j, M.mem j M.omega → M.mem j (M.app L j) ∧ AllEarlierWindows M H j (M.app L j)) :
    ∃ B, M.Map B M.omega M.omega ∧
      ∀ j, M.mem j M.omega → WitnessIndexRead M F L z a j (M.app B j) := by
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (push F (push L (push z (M.env a))))
    (fun q => WitnessIndexRead M (q 2) (q 3) (q 4) (q 5) (q 0) (q 1))
    (by unfold WitnessIndexRead WeakStageKey ExactBitPrefix; sets16410)
  change M.Rel M.omega M.omega R (WitnessIndexRead M F L z a) at r
  obtain ⟨B,bm,b⟩ := select r (by
    intro j jw
    let n := M.app L j
    have nw := (lm.2 _ jw).1
    obtain ⟨z',zRead⟩ := M.cut n (M.env z) (fun q => M.mem (q 0) (q 1)) (by sets16410)
    obtain ⟨a',aRead⟩ := M.cut n (M.env a) (fun q => M.mem (q 0) (q 1)) (by sets16410)
    change ExactBitPrefix M n z z' at zRead
    change ExactBitPrefix M n a a' at aRead
    let s := M.ordered j (M.ordered n (M.ordered z' a'))
    have key : WeakStageKey M s j n z' a' := ⟨_,_,rfl,rfl,rfl⟩
    have h := width _ jw
    have sk : M.mem s K := (k _).mpr ⟨j,n,z',a',key,jw,nw,M.omega_ord.2.1 _ nw _ h.1,
      (fun t tz => ((zRead t).mp tz).1),(fun t ta => ((aRead t).mp ta).1),h.2⟩
    obtain ⟨i,iw,hi⟩ := on _ sk
    exact ⟨i,iw,n,z',a',s,(lm.2 _ jw).2,zRead,aRead,key,hi ▸ (fm.2 _ iw).2⟩)
  exact ⟨B,bm,b⟩

theorem actual_witness_index_active_and_earlier {π l r z a K F L B j k : M.obj}
    (grid : Grid M π) (inp : Inputs M π l r z a)
    (fm : M.Map F M.omega K) (lm : M.Map L M.omega M.omega)
    (jw : M.mem j M.omega) (kw : M.mem k M.omega)
    (jk : M.mem j k) (width : M.mem (M.app L j) (M.app L k))
    (read : ∀ j, M.mem j M.omega → WitnessIndexRead M F L z a j (M.app B j)) :
    EarlierWeakCandidate M (M.app F (M.app B j)) (M.app F (M.app B k)) ∧
    WeakKeyActive M π l r (M.app L j) (M.app F (M.app B j)) M.empty M.one M.two ∧
    WeakKeyActive M π l r (M.app L k) (M.app F (M.app B k)) M.empty M.one M.two := by
  have prep j (jw : M.mem j M.omega) :
      ∃ z' a', ExactBitPrefix M (M.app L j) z z' ∧ ExactBitPrefix M (M.app L j) a a' ∧
        WeakStageKey M (M.app F (M.app B j)) j (M.app L j) z' a' ∧
        WeakKeyActive M π l r (M.app L j) (M.app F (M.app B j)) M.empty M.one M.two := by
    obtain ⟨n,z',a',s,ln,zRead,aRead,key,fs⟩ := read _ jw
    rw [←map_at lm ln] at zRead aRead key
    rw [←map_at fm fs] at key
    have zEq : same M (M.app L j) z z' := fun i iw => ((zRead i).trans (and_iff_right iw)).symm
    have aEq : same M (M.app L j) a a' := fun i iw => ((aRead i).trans (and_iff_right iw)).symm
    have c := (observed_game_inputs_is_prefix_local (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      zEq aEq).mp ((actual_inputs_iff_all_observed grid).mp inp _ (lm.2 _ jw).1)
    exact ⟨z',a',zRead,aRead,key,j,M.app L j,z',a',key,(fun _ h => h),c⟩
  obtain ⟨zj,aj,jz,ja,jKey,jActive⟩ := prep _ jw
  obtain ⟨zk,ak,kz,ka,kKey,kActive⟩ := prep _ kw
  have incl := M.omega_ord.2.1 _ (lm.2 _ kw).1 _ width
  have eq {x y t : M.obj} (h : ExactBitPrefix M (M.app L j) t x)
      (h' : ExactBitPrefix M (M.app L k) t y) : same M (M.app L j) x y :=
    fun k kj => ((h k).trans (and_iff_right kj)).trans
      ((h' k).trans (and_iff_right (incl _ kj))).symm
  exact ⟨⟨_,_,_,_,_,_,_,_,jKey,kKey,jk,width,eq jz kz,eq ja ka⟩,jActive,kActive⟩

end IU13B1.NativeProjection
