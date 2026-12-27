import IU11121FreeBlocks
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k) {F' : W.obj} {μ ρ H : V.obj}

/-- All the planar probabilities below use the same decoder z. -/
def PlaneSample (V : ZFCModel.{0}) (j x b g i d μ t u z ρ : V.obj) :=
  ∃ y b' c' f' g' l, Data V V.omega y b' c' f' g' ∧ Ranks V y b' g' l ∧
    OpenUnit V (V.app g' y) i ∧ Leb V.toSets i d μ ∧ Distribution V y b' g' l i d μ ∧
    IndependentPlane V j x b g y l i d μ t u z ρ

/-- Simultaneous avoidance of all coordinates of a support for the supplied
ground family, and of an additional set of already used columns. -/
def FreshReads {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (j H e m : V.obj) :=
  ∀ I A U, V.sub I m → V.Map A I R.events → V.sub U k → V.AtMost U m →
    ∃ s w, V.sub s R.bits ∧ V.AtMost s m ∧
      (∀ a, V.mem a I → Controls V R.space (V.app A a) s) ∧
      V.sub w k ∧ ¬ V.AtMost w m ∧ ¬ FiniteSet V w ∧
      (∀ z, V.mem z w → ¬ V.mem z U ∧ ∀ n, ¬ V.mem (V.ordered z n) s) ∧
      ∃ α, V.mem α w ∧ ReadsEvent R j (V.app H α) e

/-- Ground product events are tested by the filter, via their actual
two-row inverse image. No assertion here identifies an old set with
its reinterpretation at new reals. -/
def PlaneCodes {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (j x b g z H u ρ : V.obj) :=
  ∀ a, V.mem a u → ∃ e, V.mem e b ∧ Pre V.toSets x z a e ∧ V.app ρ a = V.app g e ∧
    (V.app ρ a = V.empty → ∀ α, V.mem α k → ¬ ReadsEvent R j (V.app H α) e) ∧
    (V.app ρ a ≠ V.empty →
      (∀ s, V.sub s k → ¬ FiniteSet V s → ∃ α, V.mem α s ∧ ReadsEvent R j (V.app H α) e) ∧
      ∀ m, V.InfiniteCard m → ¬ V.AtMost k m → FreshReads R j H e m)

theorem read_plane (pt : PairTests R F' j x b g l H)
    (ps : PlaneSample V j x b g i d μ t u z ρ) : PlaneCodes R j x b g z H u ρ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,plane⟩ := ps
  intro a ha
  obtain ⟨e,he,pre,eq⟩ := plane.2.2.2.1.2 a ha
  refine ⟨e,he,pre,eq,fun nil => pt.2.2.2.1 e he (eq.symm.trans nil),?_⟩
  intro pos
  have hit := pt.2.2.2.2 e ⟨he,fun nil => pos (eq.trans nil)⟩
  refine ⟨hit,?_⟩
  intro m inf big I A U si fam pu count
  obtain ⟨s,w,sj,sm,su,wk,bw,iw,free⟩ := outside_family R.product inf big si fam pu count
  exact ⟨s,w,sj,sm,su,wk,bw,iw,free,hit w wk iw⟩

end
end IU11121.ProductSpace
