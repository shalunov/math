import RelayShortCopyAllTestNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

def RelativeTupleTest (M : ZFCModel.{0}) (X D f A R : M.obj) :=
  ∀ x, M.mem x X → (M.mem x R ↔ M.mem x D ∧
    ∃ a, M.mem a X ∧ graphIn M X f x a ∧ M.mem a A)

private theorem relative_tuple_test_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => RelativeTupleTest M X (q 0) (q 1) (q 2) (q 3)) := by
  have h := graphIn_adm_wide M 16 1 4 5 (by decide) (by decide) (by decide)
  refine (((Emb.member M 4 3).iff
    ((Emb.member M 4 0).and ((h.and (Emb.member M 5 2)).some 5))).all 4).congr ?_
  intro X q
  simp (disch := decide) only [RelativeTupleTest, Function.update_self, Function.update_of_ne]

theorem relative_tuple_test_iff {X D f A R : M.obj} (xt : M.isTrans X)
    (dx : M.mem D X) (fx : M.mem f X) (ax : M.mem A X) (rx : M.mem R X) :
    RelativeTupleTest M X D f A R ↔
      ∀ x, M.mem x R ↔ M.mem x D ∧ ∃ a, M.atPair f x a ∧ M.mem a A := by
  constructor
  · intro h x
    constructor
    · intro xr
      obtain ⟨xd,a,aa,fa,aa'⟩ := (h _ (xt _ rx _ xr)).mp xr
      exact ⟨xd,a,(graphIn_iff xt fx (xt _ dx _ xd) aa).mp fa,aa'⟩
    · rintro ⟨xd,a,fa,aa⟩
      have xx := xt _ dx _ xd
      have yx := xt _ ax _ aa
      exact (h _ xx).mpr ⟨xd,a,yx,(graphIn_iff xt fx xx yx).mpr fa,aa⟩
  · intro h x xx
    exact (h _).trans (and_congr_right fun _ =>
      ⟨fun ⟨a,fa,aa⟩ => ⟨a,xt _ ax _ aa,(graphIn_iff xt fx xx (xt _ ax _ aa)).mpr fa,aa⟩,
      fun ⟨a,ya,fa,aa⟩ => ⟨a,(graphIn_iff xt fx xx ya).mp fa,aa⟩⟩)

theorem original_copied_full_tuple_test {X Y j D f A R : M.obj}
    (el : Elementary M X Y j) (xt : M.isTrans X) (yt : M.isTrans Y)
    (dx : M.mem D X) (fx : M.mem f X) (ax : M.mem A X) (rx : M.mem R X)
    (src : ∀ x, M.mem x R ↔ M.mem x D ∧ ∃ a, M.atPair f x a ∧ M.mem a A) :
    ∀ x, M.mem x (M.app j R) ↔ M.mem x (M.app j D) ∧
      ∃ a, M.atPair (M.app j f) x a ∧ M.mem a (M.app j A) := by
  have h := (relative_tuple_test_iff xt dx fx ax rx).mpr src
  let args := push D (push f (push A (M.env R)))
  have inside : ∀ i, i < 4 → M.mem (args i) X := by
    intro i hi
    have q : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases q with rfl|rfl|rfl|rfl
    · exact dx
    · exact fx
    · exact ax
    · exact rx
  have move : RelativeTupleTest M Y (M.app j D) (M.app j f) (M.app j A) (M.app j R) :=
    (elementary_transfer_parameters el (relative_tuple_test_adm M) 4 args rx inside).mp h
  exact (relative_tuple_test_iff yt (el.1.2 _ dx).1 (el.1.2 _ fx).1
    (el.1.2 _ ax).1 (el.1.2 _ rx).1).mp move

end IU13B2.Dyadic.InternalTree.Loom.RankSets
