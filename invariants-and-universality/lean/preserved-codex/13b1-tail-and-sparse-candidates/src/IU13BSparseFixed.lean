import IU13BSparseSlotRelation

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


include g in
theorem together (m : Mounted s₀ X Y U H)
    {Z₀ : Set V.obj} (h : Generic (internalOrder (cut_order s₀.it.orderOn s₀.left)) Z₀)
    (eq : Z₀ = segment V G Q)
    {x y z : (extension s₀.site h).obj} (i : p ∈ G) (j : q ∈ G)
    (hp : V.mem p R ∧ ∃ v b d, V.atPair p a v ∧ h.name v = (extension s₀.site h).ordered b d ∧
      (extension s₀.site h).atPair b x y)
    (hq : V.mem q R ∧ ∃ v b d, V.atPair q a v ∧ h.name v = (extension s₀.site h).ordered b d ∧
      (extension s₀.site h).atPair b x z) : y = z := by
  subst Z₀
  obtain ⟨A⟩ := stock_exists (s₀.world g)
  obtain ⟨_,_,_,tab,_,u,_⟩ := m.evaluated g A
  obtain ⟨p₀,v,b,d,e,k,n⟩ := hp
  obtain ⟨q₀,v',b',d',e',k',n'⟩ := hq
  have a₁ := s₀.active_name g A tab ⟨i,p₀⟩ e
  have a₂ := s₀.active_name g A tab ⟨j,q₀⟩ e'
  change h.name v ∈ s₀.active g A at a₁
  change h.name v' ∈ s₀.active g A at a₂
  rw [k] at a₁
  rw [k'] at a₂
  exact unique_value (factor_first u) (projects u a₁) n (projects u a₂) n'

include g in
theorem fixed [Countable V.obj] (m : Mounted s₀ X Y U H)
    {x y z : (s₀.world g).obj} (w : Viable V P a (segment V G Q) r)
    (l : V.atPair L r p) (h : V.atPair L r q)
    (one : Slot (s₀.world g) ((checkInclusion s₀.site (s₀.before g)).j a)
      (filterObj s₀.site (s₀.before g)) ((checkInclusion s₀.site (s₀.before g)).j R)
      ((checkInclusion s₀.site (s₀.before g)).j p) ((s₀.world g).ordered x y))
    (two : Slot (s₀.world g) ((checkInclusion s₀.site (s₀.before g)).j a)
      (filterObj s₀.site (s₀.before g)) ((checkInclusion s₀.site (s₀.before g)).j R)
      ((checkInclusion s₀.site (s₀.before g)).j q) ((s₀.world g).ordered x z)) : y = z := by
  obtain ⟨G',g',eq,k⟩ := through s₀ g w
  have p₀ := (slot_iff s₀ g _ _ _).mp one
  have q₀ := (slot_iff s₀ g _ _ _).mp two
  exact together s₀ g' m (s₀.before g) eq.symm
    (g'.weaker _ k p ⟨w.1,((s₀.right _).mp p₀.1).1,l⟩)
    (g'.weaker _ k q ⟨w.1,((s₀.right _).mp q₀.1).1,h⟩) p₀ q₀

end IU13B1.Sparse
