import TreeSchemes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

open Fragment

theorem stage (h : Universe V k χ H) (ω : V.mem V.omega H) : Basis V H := by
  refine ⟨h.transitive,ω,h.ordered,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b m n
    exact small_union h (h.pair m (h.pair n n))
  · intro a b m _
    obtain ⟨r,l⟩ := V.cut a (V.env b) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
    exact ⟨r,h.subset m (fun _ e => ((l _).mp e).1),l⟩
  · intro a e m _ k
    obtain ⟨r,b⟩ := V.relate a a (V.env e)
      (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
    obtain ⟨f,w,d⟩ := select b k
    exact ⟨_,small_map h m w (fun _ t => h.transitive _ m _ (w.2 _ t).1),w,d⟩
  · intro a f x m _ g n
    obtain ⟨b,w,d⟩ := V.iterate g n
    exact ⟨_,small_map h ω w (fun _ t => h.transitive _ m _ (w.2 _ t).1),w,d⟩
  · intro t e f x _ _ m _
    let r := V.sUnion (V.sUnion f)
    obtain ⟨y,d⟩ := V.cut r (push t (push e (push f (V.env x))))
      (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) (s 4) i ∧ V.atPair (s 3) i (s 0))
      (by int16410)
    refine ⟨y,h.subset (small_union h (small_union h m)) (fun _ l => ((d _).mp l).1),?_⟩
    intro j
    rw [d]
    refine ⟨And.right,fun n => ⟨?_,n⟩⟩
    obtain ⟨i,_,_,a⟩ := n
    have z : V.mem (V.pair i j) (V.sUnion f) :=
      (V.laws.union_spec _ _).mpr ⟨V.ordered i j,a,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    exact (V.laws.union_spec _ _).mpr ⟨_,z,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  · intro t e m _
    obtain ⟨a,d⟩ := available V H t e
    exact ⟨a,h.subset m (fun _ n => ((d _).mp n).1),d⟩
  · intro a t e m _ _ p
    exact replace_place h m p

end IU13B2.Dyadic.InternalTree
