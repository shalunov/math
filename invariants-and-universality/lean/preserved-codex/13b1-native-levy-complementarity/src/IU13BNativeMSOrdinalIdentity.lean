import IU13BNativeMSLiftComparison

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem ordinal_iso_literal_identity {A B H : M.obj}
    (oa : M.Ordinal A) (ob : M.Ordinal B) (hm : M.Map H A B) (onto : M.Onto H A B)
    (h : ∀ a b, M.mem a A → M.mem b A →
      (M.mem (M.app H a) (M.app H b) ↔ M.mem a b)) :
    A = B ∧ ∀ x, M.mem x A → M.app H x = x := by
  classical
  obtain ⟨D,d⟩ := M.cut A (M.env H)
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ y ≠ s 0) (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x A ∧ ∃ y, M.atPair H x y ∧ y ≠ x at d
  have exactD x : M.mem x D ↔ M.mem x A ∧ M.app H x ≠ x := by
    rw [d]
    exact and_congr_right (fun xA =>
      ⟨fun ⟨y,hy,ne⟩ e => ne ((map_at hm hy).symm.trans e),
        fun e => ⟨_,(hm.2 _ xA).2,e⟩⟩)
  have identity a (aA : M.mem a A) : M.app H a = a := by
    by_contra ne
    obtain ⟨x,xd,min⟩ := M.laws.foundation _ (nonempty_set ((exactD _).mpr ⟨aA,ne⟩))
    obtain ⟨xA,xne⟩ := (exactD _).mp xd
    have old y (yx : M.mem y x) : M.app H y = y := by
      by_contra ny
      exact min _ yx ((exactD _).mpr ⟨oa.1 _ xA _ yx,ny⟩)
    apply xne
    apply M.laws.ext
    intro y
    constructor
    · intro yx
      obtain ⟨z,zA,e⟩ := onto _ (ob.1 _ (hm.2 _ xA).1 _ yx)
      have zx := (h _ _ zA xA).mp (e.symm ▸ yx)
      exact ((old _ zx).symm.trans e) ▸ zx
    · intro yx
      exact (old _ yx) ▸ (h _ _ (oa.1 _ xA _ yx) xA).mpr yx
  refine ⟨M.laws.ext _ _ (fun a => ⟨fun aA => identity _ aA ▸ (hm.2 _ aA).1,?_⟩),identity⟩
  intro aB
  obtain ⟨b,bA,e⟩ := onto _ aB
  exact ((identity _ bA).symm.trans e) ▸ bA

end IU13B1.Large
