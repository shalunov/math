import IU13BGroundSyntax

namespace IU13B1.Ground
open IU16410 IU16410.ZFCModel IU13B1.Large
variable {M : ZFCModel.{0}}
set_option maxHeartbeats 1300000

/-! Graph form of coordinate changes and atoms. Tuple application is
only interpreted at coordinates in the domain of the tuple. -/
def ColumnRel (M : ZFCModel.{0}) (n X s t i : M.obj) :=
  M.Map s n X ∧ M.Map t n X ∧
    ∀ h, M.mem h n → h ≠ i → ∃ x, M.atPair s h x ∧ M.atPair t h x

theorem column_rel (n X s t i : M.obj) :
    ColumnRel M n X s t i ↔ column M n X s t i := by
  unfold ColumnRel column
  apply and_congr_right
  intro ms
  apply and_congr_right
  intro mt
  constructor
  · intro h a ha ne
    obtain ⟨x,u,v⟩ := h a ha ne
    exact (map_at ms u).trans (map_at mt v).symm
  intro h a ha ne
  exact ⟨_,(ms.2 _ ha).2,(h a ha ne).symm ▸ (mt.2 _ ha).2⟩

theorem bColumn (M : ZFCModel.{0}) (n X u t i : ℕ) :
    Both M (fun s => column M (s n) (s X) (s u) (s t) (s i))
      (fun s => column (hull M) (s n) (s X) (s u) (s t) (s i)) := by
  have l : Both M (fun s => ColumnRel M (s n) (s X) (s u) (s t) (s i))
      (fun s => ColumnRel (hull M) (s n) (s X) (s u) (s t) (s i)) := by
    unfold ColumnRel
    b1hull
  exact l.congr (fun _ => column_rel ..) (fun _ => column_rel ..)


theorem bProject (M : ZFCModel.{0}) (n X D i Y : ℕ) :
    Both M (fun s => project M (s n) (s X) (s D) (s i) (s Y))
      (fun s => project (hull M) (s n) (s X) (s D) (s i) (s Y)) := by
  unfold project
  repeat first | apply bColumn | apply Both.atom | apply Both.conj | apply Both.iff |
    apply Both.some | apply Both.every


theorem bCodes (M : ZFCModel.{0}) (n X U : ℕ) :
    Both M (fun s => codes M (s n) (s X) (s U))
      (fun s => codes (hull M) (s n) (s X) (s U)) := by
  unfold codes
  b1hull


theorem bMinus (M : ZFCModel.{0}) (U D Y : ℕ) :
    Both M (fun s => minus M (s U) (s D) (s Y))
      (fun s => minus (hull M) (s U) (s D) (s Y)) := by
  unfold minus
  b1hull


theorem bMeet (M : ZFCModel.{0}) (D F Y : ℕ) :
    Both M (fun s => meet M (s D) (s F) (s Y))
      (fun s => meet (hull M) (s D) (s F) (s Y)) := by
  unfold meet
  b1hull


def Atomic (M : ZFCModel.{0}) (U D i j : M.obj) (eq : Prop) :=
  ∀ s, M.mem s D ↔ M.mem s U ∧ ∃ x y, M.atPair s i x ∧ M.atPair s j y ∧
    ((eq ∧ x = y) ∨ (¬eq ∧ M.mem x y))

theorem atomic_iff {n X U D i j : M.obj} {eq : Prop}
    (c : codes M n X U) (a : M.mem i n) (b : M.mem j n) :
    Atomic M U D i j eq ↔ atom M U D i j eq := by
  unfold Atomic atom
  apply forall_congr'
  intro s
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro h
  have m := (c _).mp h
  constructor
  · rintro ⟨x,y,p,q,t⟩
    rwa [map_at m p,map_at m q]
  exact fun t => ⟨_,_,(m.2 _ a).2,(m.2 _ b).2,t⟩

theorem bConst (M : ZFCModel.{0}) (p : Prop) : Both M (fun _ => p) (fun _ => p) := by
  refine ⟨?_,fun _ => Iff.rfl⟩
  by_cases h : p
  · exact (D.equal M 0 0).congr (fun _ => iff_of_true rfl h)
  exact (D.equal M 0 0).neg.congr (fun _ => iff_of_false (fun v => v rfl) h)

theorem bAtomic (M : ZFCModel.{0}) (U D i j : ℕ) (p : Prop) :
    Both M (fun s => Atomic M (s U) (s D) (s i) (s j) p)
      (fun s => Atomic (hull M) (s U) (s D) (s i) (s j) p) := by
  unfold Atomic
  repeat first | apply Both.atom | apply Both.pair | apply Both.equal | apply Both.iff |
    apply Both.conj | apply Both.disj | apply Both.some | apply Both.every | apply bConst



end IU13B1.Ground
