import IU13BDownTuple

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

def Requests (M : ZFCModel.{0}) (T F : M.obj) :=
  M.AtMost F M.omega ∧ ∀ f, M.mem f F → M.Map f T T

def Stable (M : ZFCModel.{0}) (X F : M.obj) :=
  ∀ f, M.mem f F → ∀ x, M.mem x X → M.mem (M.app f x) X

theorem combine (a : Requests M T F) (b : Requests M T G) :
    ∃ H, Requests M T H ∧ M.sub F H ∧ M.sub G H := by
  obtain ⟨H,h,e⟩ := join_small a.1 b.1
  exact ⟨H,⟨h,fun _ t => ((e _).mp t).elim (a.2 _) (b.2 _)⟩,fun _ r => (e _).mpr (.inl r),
    fun _ r => (e _).mpr (.inr r)⟩

theorem add (a : Requests M T F) (m : M.Map f T T) :
    ∃ H, Requests M T H ∧ M.sub F H ∧ M.mem f H := by
  obtain ⟨H,h,e⟩ := small_add a.1 f
  exact ⟨H,⟨h,fun _ t => ((e _).mp t).elim (a.2 _) (fun q => q.symm ▸ m)⟩,
    fun _ r => (e _).mpr (.inl r),(e _).mpr (.inr rfl)⟩

theorem blank (M : ZFCModel.{0}) (T : M.obj) : Requests M T M.empty :=
  ⟨small_one (x := T) (fun _ h => (M.laws.empty_spec _ h).elim),fun _ h => (M.laws.empty_spec _ h).elim⟩

def Rejects (M : ZFCModel.{0}) (φ : Formula) (T p y : M.obj) :=
  ∃ q, q = M.ordered y p ∧ ¬Eval M T φ q

theorem dRejects (M : ZFCModel.{0}) (φ : Formula) (T p y : Nat) :
    M.D (fun s => Rejects M φ (s T) (s p) (s y)) := by
  unfold Rejects
  apply D.some
  exact (D.orderedEq M 0 (y+1) (p+1)).both (dEval M φ (T+1) 0).neg

theorem counter (M : ZFCModel.{0}) (T : M.obj) (φ : Formula) :
    ∃ f, M.Map f T T ∧ ∀ p, M.mem p T →
      (∃ y, M.mem y T ∧ Rejects M φ T p y) → Rejects M φ T p (M.app f p) := by
  obtain ⟨R,d⟩ := M.relate T T (M.env T)
    (fun s => (∃ y, M.mem y (s 2) ∧ Rejects M φ (s 2) (s 0) y) → Rejects M φ (s 2) (s 0) (s 1))
    (by repeat first | apply dRejects | apply D.imp | apply D.atom | apply D.both | apply D.some)
  change M.Rel T T R (fun p x => (∃ y, M.mem y T ∧ Rejects M φ T p y) → Rejects M φ T p x) at d
  apply select d
  intro p hp
  by_cases e : ∃ y, M.mem y T ∧ Rejects M φ T p y
  · obtain ⟨y,hy,v⟩ := e
    exact ⟨y,hy,fun _ => v⟩
  exact ⟨p,hp,fun u => (e u).elim⟩

theorem counter_example {φ : Formula}
    (m : ∀ p, M.mem p T → (∃ y, M.mem y T ∧ Rejects M φ T p y) → Rejects M φ T p (M.app f p))
    (s : M.sub X T) (p : Paired M X) (l : ∀ x, M.mem x X → M.mem (M.app f x) X)
    (a : Nat → M.obj) (ha : ∀ i, M.mem (a i) X)
    (u : ∀ y, M.mem y X → Sat M T M.mem (push y a) φ) :
    ∀ y, M.mem y T → Sat M T M.mem (push y a) φ := by
  intro y hy
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,ht,v⟩ := tuple p (width φ) a ha
  have r : Rejects M φ T t y := ⟨_,rfl,fun j => bad ((eval_iff T φ (fits_push v y)).mp j)⟩
  obtain ⟨_,rfl,no⟩ := m t (s _ ht) ⟨y,hy,r⟩
  exact no ((eval_iff T φ (fits_push v _)).mpr (u _ (l _ ht)))

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
