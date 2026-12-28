import LoomLabelPool
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

theorem pool_next (h : Universe V k d H) (p : V.mem P H) (m : V.mem x H)
    (l : ∀ y, V.mem y x → Pool V H P y) : Pool V H P x := by
  obtain ⟨T,z,r,w⟩ := pool_union h m l
  obtain ⟨B,b⟩ := V.cut (V.sUnion (V.sUnion T)) (push x (V.env T))
    (fun s => ∃ y, V.mem y (s 1) ∧ V.atPair (s 2) y (s 0)) (by int16410)
  have t := h.subset (InternalTree.small_union h (InternalTree.small_union h z))
    (fun _ a => ((b _).mp a).1)
  obtain ⟨u,g⟩ := V.cartesian B P
  have y := h.ordered m (small_product h t p g)
  let D := V.adjoin T (V.ordered x u)
  have bound : V.mem D H := InternalTree.small_union h (h.pair z (h.pair y y))
  have up {i j} (a : V.atPair T i j) : V.atPair D i j := (V.adjoin_iff _ _ _).mpr (.inl a)
  refine ⟨D,bound,?_,u,(V.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro i j a
  rcases (V.adjoin_iff _ _ _).mp a with e|e
  · obtain ⟨k,s⟩ := r i j e
    constructor
    · intro y d
      obtain ⟨_,b,c⟩ := k _ d
      exact ⟨_,up b,c⟩
    intro v p f
    obtain ⟨_,l,k⟩ := s v p f
    exact ⟨_,l,up k⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  constructor
  · intro y d
    obtain ⟨_,v⟩ := w _ d
    exact ⟨_,up v,fun _ a => (product_entry g _ _).mpr
      ⟨(b _).mpr ⟨second_bound v,_,d,v⟩,a⟩⟩
  intro v p f
  obtain ⟨_,a,y,t⟩ := (b _).mp ((product_entry g _ _).mp f).1
  exact ⟨a,y,up t⟩

def NamePool (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ P x, V.mem P U → V.mem x U → Pool V U P x

theorem regular_pool (h : Universe V k d H) : NamePool V H := by
  intro P x p m
  obtain ⟨B,b⟩ := V.cut H (push H (V.env P))
    (fun s => ¬ Pool V (s 1) (s 2) (s 0))
    (by unfold Pool
        repeat first | apply dLabels | apply ZFCModel.D.some | apply ZFCModel.D.neg |
          apply ZFCModel.D.both | apply ZFCModel.D.atom | apply ZFCModel.D.atPair)
  change ∀ y, V.mem y B ↔ V.mem y H ∧ ¬ Pool V H P y at b
  by_contra no
  obtain ⟨a,u,t⟩ := V.laws.foundation B
    (fun eq => V.laws.empty_spec x (eq ▸ (b x).mpr ⟨m,no⟩))
  obtain ⟨y,v⟩ := (b _).mp u
  exact v (pool_next h p y (fun _ i =>
    Classical.byContradiction fun z => t _ i ((b _).mpr ⟨h.transitive _ y _ i,z⟩)))

end IU13B2.Dyadic.InternalTree.Loom
