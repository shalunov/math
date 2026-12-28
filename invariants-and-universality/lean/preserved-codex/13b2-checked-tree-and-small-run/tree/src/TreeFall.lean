import FragObstruction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

/-- The label at the next internal index is an exact edge successor. -/
def Branch (V : ZFCModel.{0}) (T E b : V.obj) :=
  V.Map b V.omega T ∧ ∀ i, V.mem i V.omega →
    V.atPair E (V.app b i) (V.app b (V.succ i))

def Rank (V : ZFCModel.{0}) (T E R f : V.obj) :=
  V.Map f T R ∧ ∀ x y, V.mem x T → V.mem y T → V.atPair E x y →
    V.mem (V.app f y) (V.app f x)

theorem excludes (h : Rank V T E R f) (b₀ : Branch V T E b) : False := by
  obtain ⟨S,a⟩ := V.cut R (push b (push f (V.env V.omega)))
    (fun e => ∃ i x, V.mem i (e 3) ∧ V.atPair (e 1) i x ∧ V.atPair (e 2) x (e 0))
    (by int16410)
  change ∀ z, V.mem z S ↔ V.mem z R ∧ ∃ i x, V.mem i V.omega ∧
    V.atPair b i x ∧ V.atPair f x z at a
  have image (i) (m : V.mem i V.omega) : V.mem (V.app f (V.app b i)) S := by
    obtain ⟨u,v⟩ := b₀.1.2 i m
    obtain ⟨w,d⟩ := h.1.2 _ u
    exact (a _).mpr ⟨w,i,_,m,v,d⟩
  obtain ⟨z,l,min⟩ := V.laws.foundation _ (nonempty_set (image _ V.laws.infinity.1.1))
  obtain ⟨_,i,x,m,u,v⟩ := (a z).mp l
  have k := V.laws.infinity.1.2 _ m
  have r := h.2 _ _ (b₀.1.2 _ m).1 (b₀.1.2 _ k).1 (b₀.2 i m)
  have eq : V.app f (V.app b i) = z :=
    (congrArg (V.app f) (map_at b₀.1 u)).trans (map_at h.1 v)
  rw [eq] at r
  exact min _ r (image _ k)

end IU13B2.Dyadic.InternalTree
