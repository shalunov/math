import TreeSmall
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

open Fragment

theorem small_map (h : Universe V k χ H) (a : V.mem A H) (m : V.Map f A B)
    (w : ∀ x, V.mem x A → V.mem (V.app f x) H) : V.mem f H := by
  refine closed_small h ?_ ?_
  · intro z hz
    obtain ⟨x,c,rfl⟩ := m.1 _ hz
    exact h.ordered (h.transitive _ a _ c) (w _ c)
  obtain ⟨r,d⟩ := V.relate f A (V.env H)
    (fun s => ∃ y, s 0 = V.ordered (s 1) y) (by int16410)
  change V.Rel f A r (fun z x => ∃ y, z = V.ordered x y) at d
  refine ZFCModel.trans (disjoint_codes d ?_ ?_) (small_mem h a)
  · intro z hz
    obtain ⟨i,hi,e⟩ := m.1 _ hz
    exact ⟨i,hi,_,e⟩
  rintro _ _ i u v _ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact congrArg (V.ordered i) ((map_at m (x := i) (y := y) u).symm.trans (map_at m v))

theorem small_product (h : Universe V k χ H) (a : V.mem A H) (b : V.mem B H)
    (p : V.Product A B T) : V.mem T H := by
  obtain ⟨J,j⟩ := V.cartesian k k
  apply closed_small h _ (ZFCModel.trans (product_bound p j
    (small_mem h a) (small_mem h b)) (V.square h.infinite j))
  intro z hz
  obtain ⟨i,l,m,n,rfl⟩ := (p _).mp hz
  exact h.ordered (h.transitive _ a _ m) (h.transitive _ b _ n)

theorem small_union (h : Universe V k χ H) (a : V.mem X H) : V.mem (V.sUnion X) H := by
  obtain ⟨S,t,m,e⟩ := (h.member _).mp a
  apply h.subset_member t e
  intro i n
  obtain ⟨_,p,q⟩ := (V.laws.union_spec _ _).mp n
  exact t _ (t _ m _ p) _ q

theorem local_value (t : V.isTrans U) (u : Place V U T E x y) : V.mem y U := by
  obtain ⟨p,m,_,v⟩ := u
  exact (Fragment.components t (t _ m _ v)).2

/-- Two instances of Separation, the latter unbounded in the local
universe only in the variable for the partial graph. -/
def Available (V : ZFCModel.{0}) (U T E A : V.obj) :=
  ∀ x, V.mem x A ↔ V.mem x T ∧ ∃ y, Place V U T E x y

def Section (V : ZFCModel.{0}) (T E f x y : V.obj) :=
  ∀ j, V.mem j y ↔ ∃ i, V.mem i T ∧ V.atPair E x i ∧ V.atPair f i j

theorem available (V : ZFCModel.{0}) (U T E : V.obj) : ∃ A, Available V U T E A := by
  obtain ⟨A,m⟩ := V.cut T (push U (push T (V.env E)))
    (fun s => ∃ y, Place V (s 1) (s 2) (s 3) (s 0) y)
    (by apply D.some; exact dPlace V 2 3 4 1 0)
  exact ⟨A,m⟩

end IU13B2.Dyadic.InternalTree
