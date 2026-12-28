import IU13BNativePayoffStage
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B.ModelBT.Wadge.Projective
universe u
variable {M : ZFCModel.{u}} {F d x b b' n : M.obj}

def NativeMalformed (M : ZFCModel.{u}) (F d x b : M.obj) :=
  ∃ s t, M.mem s F ∧ M.mem t F ∧ M.app d s = M.app b M.empty ∧
    M.app d t = M.app b M.one ∧ M.sub s t ∧ M.mem (M.app d t) x ∧ ¬M.mem (M.app d s) x

def NativeLevel (M : ZFCModel.{u}) (F d x b n : M.obj) :=
  ∃ s, M.mem s F ∧ M.Map s n M.omega ∧ M.sub s b ∧ M.mem (M.app d s) x

theorem native_path_decomposition :
    pathCheck M F d x b ↔ NativeMalformed M F d x b ∨
      ∀ n, M.mem n M.omega → NativeLevel M F d x b n := Iff.rfl

/-- For every internally finite stage, its actual variable word is
unchanged by a Baire prefix agreement. Works even when n is not
externally standard. -/
theorem native_level_prefix (hn : M.mem n M.omega)
    (bm : M.Map b M.omega M.omega) (b'm : M.Map b' M.omega M.omega)
    (sameB : extendsAt M n b b') :
    NativeLevel M F d x b n ↔ NativeLevel M F d x b' n := by
  have h {s : M.obj} (m : M.Map s n M.omega) : M.sub s b ↔ M.sub s b' := by
    constructor <;> intro inc p hp
    · obtain ⟨i,hi,rfl⟩ := m.1 _ hp
      have iw := M.omega_ord.1 _ hn _ hi
      have eq := (map_at bm (inc _ (m.2 _ hi).2)).symm.trans (sameB _ hi)
      exact eq.symm ▸ (b'm.2 _ iw).2
    · obtain ⟨i,hi,rfl⟩ := m.1 _ hp
      have iw := M.omega_ord.1 _ hn _ hi
      have eq := (map_at b'm (inc _ (m.2 _ hi).2)).symm.trans (sameB _ hi).symm
      exact eq.symm ▸ (bm.2 _ iw).2
  unfold NativeLevel
  apply exists_congr; intro s
  exact and_congr_right fun _ => and_congr_right fun m => and_congr (h m) Iff.rfl

/-- The malformed-input witness is invariant under the exact two
Baire reads it originally makes. -/
theorem native_malformed_prefix (hz : M.app b M.empty = M.app b' M.empty)
    (ho : M.app b M.one = M.app b' M.one) :
    NativeMalformed M F d x b ↔ NativeMalformed M F d x b' := by
  unfold NativeMalformed
  rw [hz,ho]

end IU13B.ModelBT.Wadge.Projective
