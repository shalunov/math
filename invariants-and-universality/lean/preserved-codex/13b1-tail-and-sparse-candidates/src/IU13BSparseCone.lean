import IU13BSparseRestriction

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


open InternalTree.Reading
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ : (s₀.world g).obj}
variable (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)

include d₀ i in
theorem restricted [Countable V.obj] (m : Mounted s₀ X Y U H)
    (l : Lookup (s₀.world g) S₀ ((checkInclusion s₀.site (s₀.before g)).j R)
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g)) ρ)
    (r : Roster (s₀.world g) T₀ B₀ S₀)
    (w : FirstMaster (s₀.world g) T₀ B₀ S₀ t₀ F₀ w₀ c₀)
    (mr : V.mem p R) (slot : V.atPair p a u)
    (read : (s₀.before g).name u = (s₀.world g).ordered c₀ b₀)
    {Z₀ : Set (s₀.world g).obj}
    (b : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k) v)) Z₀)
    (z : (checkInclusion s₀.site (s₀.before g)).j p ∈ Z₀) :
    Pull (s₀.world g) S₀ ρ Z₀ = SetOf (s₀.world g) F₀ := by
  let e := checkInclusion s₀.site (s₀.before g)
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have c : Cut V J a Q := fun _ => ⟨fun j =>
    ⟨cut_inside s₀.left k (o.1 _ i) _ j,((s₀.left _).mp j).2⟩,fun j =>
      (s₀.left _).mpr ⟨((k _).mp j.1).1,j.2⟩⟩
  obtain ⟨B,h,eq,rfl⟩ := Tail.reverse (cut_order s₀.it.orderOn k)
    (cut_projection s₀.it o k) s₀.here c (s₀.before g) e v b
  obtain ⟨F,b',rfl⟩ := enlarge_filter s₀.it d₀ k h
  obtain ⟨q,j,he⟩ := z
  obtain rfl := e.inj _ _ he
  exact restriction s₀ b' m i o k (s₀.before g) (eq.trans (segment_twice s₀.left k (o.1 _ i)))
    l r w ⟨j.1,mr⟩ slot read

end IU13B1.Sparse
