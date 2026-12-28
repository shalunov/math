import IU13BSparseLink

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


variable {Y₀ ρ : (s₀.world g).obj}
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) Y₀)
  (B₀ : Presentation (tripleOrder A₀))

include v₀ z₀ in
theorem slot_pull (m : Mounted s₀ X Y U H) (l : Link s₀ g A₀ Y₀ ρ) :
    let e := checkInclusion s₀.site (s₀.before g)
    Pull (s₀.world g) Y₀ ρ (s₀.active g A₀) = projected e (segment V G R) := by
  intro e
  obtain ⟨_,_,_,tab,seen,_⟩ := m.evaluated g A₀
  ext x
  constructor
  · rintro ⟨i,c,b,d⟩
    obtain ⟨p,⟨j,q,w,h⟩,rfl⟩ := (v₀ _).mp i
    exact ⟨p,(seen _ _ j h).mpr ⟨w,fun u k =>
      z₀.weaker c b _ ((l _ i _ (z₀.valid _ b)).mp d u k)⟩,rfl⟩
  rintro ⟨p,k,rfl⟩
  obtain ⟨q,w⟩ := prefix_exists V p a
  have i := (v₀ _).mpr ⟨p,⟨k.2,q,s₀.restrict_mem g k w,w⟩,rfl⟩
  refine ⟨i,?_⟩
  by_cases b : ∃ u, V.atPair p a u
  · obtain ⟨u,t⟩ := b
    have y := s₀.active_name g A₀ tab k t
    refine ⟨_,y,(l _ i _ (z₀.valid _ y)).mpr ?_⟩
    intro v r
    obtain rfl := ((s₀.it.conditions _).mp ((s₀.right _).mp k.2).1).1.2.1 _ _ _ t r
    exact IU11121.Forcing.self (z₀.valid _ y)
  obtain ⟨c,y⟩ := z₀.nonempty
  exact ⟨_,y,(l _ i _ (z₀.valid _ y)).mpr (fun _ d => (b ⟨_,d⟩).elim)⟩

include s₀ in
theorem prior_cut : Cut V R a Q := by
  have sub : V.sub a (V.succ a) := fun _ j => (V.mem_succ _ _).mpr (.inl j)
  exact fun _ => ⟨fun i => ⟨cut_inside s₀.left s₀.right sub _ i,((s₀.left _).mp i).2⟩,
    fun i => (s₀.left _).mpr ⟨((s₀.right _).mp i.1).1,i.2⟩⟩

include z₀ in
theorem slot_generic (m : Mounted s₀ X Y U H) (l : Link s₀ g A₀ Y₀ ρ) :
    Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn s₀.right) v₀))
      (Pull (s₀.world g) Y₀ ρ (s₀.active g A₀)) := by
  rw [slot_pull s₀ g A₀ z₀ v₀ m l]
  have sub : V.sub a (V.succ a) := fun _ j => (V.mem_succ _ _).mpr (.inl j)
  exact quotient_generic (cut_order s₀.it.orderOn s₀.right)
    (cut_projection s₀.it (ord_mem V.laws.omegaTwo_spec.1.1 s₀.next) s₀.right)
    s₀.here (prior_cut s₀) s₀.site (s₀.before g) (s₀.after g)
    (segment_twice s₀.left s₀.right sub).symm v₀

end IU13B1.Sparse
