import IU13BTailThrough
import IU13BTailSlot

namespace IU13B1.Tail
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


include z₀
theorem assign [Countable V.obj] (m : Mounted s₀ X Y U H)
    (i : V.mem p R) (k : Viable V P a (segment V G Q) p) :
    let K := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    ∃ B, K.AtMost B K.omega ∧ K.sub B (C K) ∧ ∀ x y, real K x → real K y → ¬K.mem x B →
      ∃ r, V.mem r R ∧ V.atPair L r p ∧ Viable V P a (segment V G Q) r ∧
        Slot K (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) (e.j r) (K.ordered x y) := by
  intro K e
  obtain ⟨permittedSlot,put⟩ := realize s₀ g i k
  obtain ⟨_,_,_,tab,_⟩ := m.evaluated g A₀
  have start : ∃ t, Triple A₀ t ∧ ∀ u, V.atPair p a u →
      Refines (tripleOrder A₀) t ((s₀.before g).name u) := by
    by_cases w : ∃ u, V.atPair p a u
    · obtain ⟨u,d⟩ := w
      have valid := tab.names u (permittedSlot u d)
      refine ⟨_,valid,?_⟩
      intro v l
      obtain rfl := ((s₀.it.conditions _).mp k.1).1.2.1 _ _ _ d l
      exact IU11121.Forcing.self valid
    obtain ⟨t,d⟩ := z₀.nonempty
    exact ⟨t,z₀.valid _ d,fun _ l => (w ⟨_,l⟩).elim⟩
  obtain ⟨t,t₀,lo⟩ := start
  let j : Inclusion K K := ⟨id,fun _ _ l => l,fun _ x =>
    ⟨fun h => ⟨x,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩⟩
  obtain ⟨B,c,u,fresh⟩ := alter j (fun x => ⟨x,rfl⟩) t₀
  refine ⟨B,c,u,?_⟩
  intro x y hx hy ne
  obtain ⟨b,d,r,l⟩ := fresh x y hx hy ne
  obtain ⟨v,hv,eq⟩ := tab.full _ r.1
  have link (z) (h : V.atPair p a z) : linked V D a (segment V G Q) v z := by
    apply (tab.compares _ _ hv (permittedSlot z h)).mp
    rw [eq]
    exact (r.trans (lo z h)).2.2
  obtain ⟨q,mq,pq,vq,edge⟩ := put v hv link
  exact ⟨q,mq,pq,vq,(slot_iff s₀ g q x y).mpr ⟨mq,v,b,d,edge,eq,l⟩⟩

end IU13B1.Tail
