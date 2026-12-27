import DouchaSimpleRowLegality16410

/-! First-order good states of the actual model-internal simple-row
execution, including the same flag/base cut and every earlier zero. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 42000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawSimpleFlags (M : ZFCModel.{0}) (n flags r B z : M.obj) : Prop :=
  ∀ i v, M.mem i n → M.atPair r i v → ((M.atPair flags i z → M.mem v B) ∧ (M.mem v B → M.atPair flags i z))

theorem dRawSimpleFlags (M : ZFCModel.{0}) (n flags r B z : Nat) :
    M.D (fun e => RawSimpleFlags M (e n) (e flags) (e r) (e B) (e z)) := by
  unfold RawSimpleFlags
  iterate 2 apply D.every
  exact (D.atom M 1 (n+2)).imp ((D.atPair M (r+2) 1 0).imp
    (((D.atPair M (flags+2) 1 (z+2)).imp (D.atom M 0 (B+2))).both
    ((D.atom M 0 (B+2)).imp (D.atPair M (flags+2) 1 (z+2)))))

theorem raw_simple_flags_iff {n flags r B A : M.obj}
    (F : M.Map flags n M.two) (R : M.Map r n A) :
    RawSimpleFlags M n flags r B M.empty ↔
      ∀ i, M.mem i n → (M.app flags i = M.empty ↔ M.mem (M.app r i) B) := by
  constructor
  · intro H i ni
    have h := H _ _ ni (R.2 _ ni).2
    exact ⟨fun eq => h.1 (eq ▸ (F.2 _ ni).2),fun b => map_at F (h.2 b)⟩
  · intro H i v ni vr
    have eq := map_at R vr
    exact ⟨fun z => eq ▸ (H _ ni).mp (map_at F z),
      fun b => ((H _ ni).mpr (eq.symm ▸ b)) ▸ (F.2 _ ni).2⟩

def RawRowDone (M : ZFCModel.{0}) (r ranks id stage : M.obj) : Prop :=
  ∀ j i, M.mem j stage → M.atPair ranks j i → M.atPair r i id

theorem dRawRowDone (M : ZFCModel.{0}) (r ranks id stage : Nat) :
    M.D (fun e => RawRowDone M (e r) (e ranks) (e id) (e stage)) := by
  unfold RawRowDone
  repeat first | apply D.atPair | apply D.atom | apply D.every | apply D.imp

theorem raw_row_done_iff {n r ranks id stage count A active : M.obj}
    (R : M.Map r n A) (Rank : M.Map ranks count active)
    (left : M.sub stage count) (right : M.sub active n) :
    RawRowDone M r ranks id stage ↔
      ∀ j, M.mem j stage → M.app r (M.app ranks j) = id := by
  constructor
  · intro H j jm
    exact map_at R (H _ _ jm (Rank.2 _ (left _ jm)).2)
  · intro H j i jm ij
    exact (map_at Rank ij) ▸ (H j jm ▸ (R.2 _ (right _ (Rank.2 _ (left _ jm)).1)).2)

def RawReadback (M : ZFCModel.{0}) (N old new : M.obj) : Prop :=
  ∀ t v, M.mem t N → M.atPair old t v → M.atPair new t v

theorem dRawReadback (M : ZFCModel.{0}) (N old new : Nat) :
    M.D (fun e => RawReadback M (e N) (e old) (e new)) := by
  unfold RawReadback
  repeat first | apply D.atPair | apply D.atom | apply D.every | apply D.imp

theorem raw_readback_iff {N old new A B : M.obj} (O : M.Map old N A) (J : M.Map new N B) :
    RawReadback M N old new ↔ (∀ t, M.mem t N → M.app new t = M.app old t) := by
  constructor
  · intro H t ht
    exact map_at J (H _ _ ht (O.2 _ ht).2)
  · intro H t v ht tv
    exact ((H t ht).trans (map_at O tv)) ▸ (J.2 _ ht).2

def RawSimpleGood (M : ZFCModel.{0})
    (B L R A mul id omega z d e n top flags costs N space parent depth paths lo hi x y
      ranks initial stage state : M.obj) : Prop :=
  ∃ l r p q val, RawPackState M state l r p q val ∧
    RawSlimStepState M B L R A mul id omega z d e n top flags costs N space parent depth paths lo hi x y l r p q val ∧
    RawSimpleFlags M n flags r B z ∧ RawRowDone M r ranks id stage ∧ RawReadback M N initial val

theorem dRawSimpleGood (M : ZFCModel.{0})
    (B L R A mul id omega z d e n top flags costs N space parent depth paths lo hi x y
      ranks initial stage state : Nat) :
    M.D (fun s => RawSimpleGood M (s B) (s L) (s R) (s A) (s mul) (s id) (s omega) (s z)
      (s d) (s e) (s n) (s top) (s flags) (s costs) (s N) (s space) (s parent) (s depth) (s paths)
      (s lo) (s hi) (s x) (s y) (s ranks) (s initial) (s stage) (s state)) := by
  unfold RawSimpleGood
  iterate 5 apply D.some
  exact (dRawPackState M (state+5) 4 3 2 1 0).both
    ((dRawSlimStepState M (B+5) (L+5) (R+5) (A+5) (mul+5) (id+5) (omega+5) (z+5)
      (d+5) (e+5) (n+5) (top+5) (flags+5) (costs+5) (N+5) (space+5) (parent+5) (depth+5)
      (paths+5) (lo+5) (hi+5) (x+5) (y+5) 4 3 2 1 0).both
    ((dRawSimpleFlags M (n+5) (flags+5) 3 (B+5) (z+5)).both
    ((dRawRowDone M 3 (ranks+5) (id+5) (stage+5)).both (dRawReadback M (N+5) (initial+5) 0))))

theorem simple_good_graph (M : ZFCModel.{0}) (Box count B L R A mul id d e n flags costs N
    space parent depth paths lo hi x y ranks initial : M.obj) :
    ∃ Good, M.Rel (M.succ count) Box Good (fun i state =>
      RawSimpleGood M B L R A mul id M.omega M.empty d e n (M.succ n) flags costs N
        space parent depth paths lo hi x y ranks initial i state) := by
  let params := push B (push L (push R (push A (push mul (push id (push M.omega (push M.empty (push d (push e (push n (push (M.succ n) (push flags (push costs (push N (push space (push parent (push depth (push paths (push lo (push hi (push x (push y (push ranks (M.env initial))))))))))))))))))))))))
  obtain ⟨G,HG⟩ := M.relate (M.succ count) Box params (fun s =>
    RawSimpleGood M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13)
      (s 14) (s 15) (s 16) (s 17) (s 18) (s 19) (s 20) (s 21) (s 22) (s 23) (s 24) (s 25) (s 26) (s 0) (s 1))
    (dRawSimpleGood M 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 0 1)
  exact ⟨G,HG⟩

end IU16410.DouchaMixed
