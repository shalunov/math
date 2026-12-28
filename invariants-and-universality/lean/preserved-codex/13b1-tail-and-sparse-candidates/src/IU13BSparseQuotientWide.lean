import IU13BSparseFixed

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


include z₀ in
theorem quotient_spread [Countable V.obj] (m : Mounted s₀ X Y U H)
    (t : Cut V P d J) (o : V.Ordinal d) (i : V.mem a d)
    {Y₀ : (s₀.world g).obj} (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀) :
    Spread (s₀.world g) Y₀ ((checkInclusion s₀.site (s₀.before g)).j L) := by
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  obtain ⟨p,h⟩ := (s₀.after g).nonempty
  obtain ⟨q,c⟩ := prefix_exists V p a
  obtain ⟨B,b,_,k⟩ := assign s₀ g A₀ z₀ m h.2
    ⟨((s₀.right _).mp h.2).1,q,s₀.restrict_mem g h c,c⟩
  obtain ⟨x,j,n⟩ := outside_small b
  obtain ⟨N,z⟩ := slot_rows (filterObj s₀.site (s₀.before g)) (e.j R) Y₀ (e.j a) j
  apply spread_from (tail_order e (cut_order s₀.it.orderOn t) v) z
  · intro y hy
    obtain ⟨r,r₀,_,w,l⟩ := k x y j hy n
    have sub : V.sub (V.succ a) d := fun _ a' =>
      ((V.mem_succ _ _).mp a').elim (o.1 _ i _) (fun f => f.symm ▸ i)
    exact ⟨_,(v _).mpr ⟨r,⟨cut_inside s₀.right t sub _ r₀,w.2⟩,rfl⟩,l⟩
  intro y z p q r _ _ hp hq l u hr rp rq
  obtain ⟨p,_,rfl⟩ := (v _).mp hp
  obtain ⟨q,_,rfl⟩ := (v _).mp hq
  obtain ⟨r,mr,rfl⟩ := (v _).mp hr
  exact fixed s₀ g m (r := r) ⟨((t _).mp mr.1).1,mr.2⟩
    ((e.graph _ _ _).mp rp) ((e.graph _ _ _).mp rq) l u

end IU13B1.Sparse
