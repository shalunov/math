import IU13BTailReverse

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


include g
theorem through [Countable V.obj] (k : Viable V P a (segment V G Q) p) :
    ∃ H, Generic (internalOrder s₀.it.orderOn) H ∧ segment V H Q = segment V G Q ∧ p ∈ H := by
  let e := checkInclusion s₀.site (s₀.before g)
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨B,w⟩ := quotient_set e P Q a (filter_mem s₀.site (s₀.before g))
    (fun _ d => (s₀.before g).valid _ d)
  let o := tail_order e s₀.it.orderOn w
  obtain ⟨F,u,v⟩ := generate (internalOrder o) ((w _).mpr ⟨p,k,rfl⟩)
  obtain ⟨H,m,l,rfl⟩ := reverse s₀.it.orderOn s₀.it.projections s₀.here s₀.left (s₀.before g) e w u
  obtain ⟨x,h,j⟩ := v
  obtain rfl := e.inj _ _ j
  exact ⟨H,m,l.symm,h⟩

theorem realize [Countable V.obj] (i : V.mem p R)
    (k : Viable V P a (segment V G Q) p) :
    (∀ u, V.atPair p a u → permitted V T a (segment V G Q) u) ∧
      ∀ v, permitted V T a (segment V G Q) v →
        (∀ u, V.atPair p a u → linked V D a (segment V G Q) v u) →
          ∃ r, V.mem r R ∧ V.atPair L r p ∧ Viable V P a (segment V G Q) r ∧ V.atPair r a v := by
  obtain ⟨H,u,eq,m⟩ := through s₀ g k
  rw [←eq]
  have b : p ∈ segment V H R := ⟨m,i⟩
  refine ⟨fun _ t => s₀.slot u b t,?_⟩
  intro v hv l
  obtain ⟨x,t⟩ := prefix_exists V p a
  obtain ⟨r,y,r₀,r₁,j,z,_,d⟩ := s₀.supply u b t (s₀.restrict_mem u b t) hv l
  exact ⟨r,r₀,r₁,⟨((s₀.right _).mp r₀).1,y,z,j⟩,d⟩

end IU13B1.Tail
