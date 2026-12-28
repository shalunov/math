import IU13BNativeMSPackedRankBranches
import IU13BNativeExactNumericGap

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem frozen_weak_complement_has_no_new_numeric_gap (e : Inclusion M E)
    {π i q S q' S' θ F O J F' O' J' T T' : M.obj}
    (tree : WeakPackedCode M π F O J θ T)
    (tree' : WeakPackedCode M π F' O' J' θ T')
    (no : ¬NumericGap M π i q S q' S')
    (ground : ∀ l r, real M l → real M r →
      PackedGameBranch M θ T l r → ¬NumericGame M π i q S l r)
    (ground' : ∀ l r, real M l → real M r →
      PackedGameBranch M θ T' l r → ¬NumericGame M π i q' S' l r)
    (lift : ∀ l r, real E l → real E r → ¬NumericGame E (e.j π) (e.j i) (e.j q) (e.j S) l r →
      PackedGameBranch E (e.j θ) (e.j T) l r)
    (lift' : ∀ l r, real E l → real E r → ¬NumericGame E (e.j π) (e.j i) (e.j q') (e.j S') l r →
      PackedGameBranch E (e.j θ) (e.j T') l r) :
    ¬NumericGap E (e.j π) (e.j i) (e.j q) (e.j S) (e.j q') (e.j S') := by
  have disjoint l r (lr : real M l) (rr : real M r) :
      ¬(PackedGameBranch M θ T l r ∧ PackedGameBranch M θ T' l r) :=
    fun h => no ⟨l,r,lr,rr,ground _ _ lr rr h.1,ground' _ _ lr rr h.2⟩
  have absolute := packed_game_nonoverlap_check e (weak_packed_tracks tree) (weak_packed_tracks tree')
    (weak_packed_closed_under_cuts tree) (weak_packed_closed_under_cuts tree') disjoint
  rintro ⟨l,r,lr,rr,no,no'⟩
  exact absolute _ _ ⟨lift _ _ lr rr no,lift' _ _ lr rr no'⟩

end IU13B1.NativeProjection
