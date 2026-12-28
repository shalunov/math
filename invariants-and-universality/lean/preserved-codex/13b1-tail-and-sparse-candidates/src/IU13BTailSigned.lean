import IU13BTailCoded
import IU13BTailPossible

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


open IU13B.ModelBT.Wadge.Projective.Short

def Signed (X : (s₀.world g).obj) :=
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let b := factor_first z₀
  ∃ d, ∃ i : V.mem a d, ∃ d₀ : V.mem d V.omegaTwo, V.Cofinality V.omegaOne d ∧
    ∃ J, ∃ t : Cut V P d J,
      ∃ Y, ∃ v : Carrier e J a (segment V G Q) Y,
      let o := tail_order e (cut_order s₀.it.orderOn t) v
      let B := Cross.graph o
      ∃ u : Generic (internalOrder o) (projected e (segment V G J)),
      let W := extension B u
      let k := checkInclusion B u
      FactorTower k A₀ z₀ ∧
      ∃ f h U r p q t₀ D y A, GraphName B (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) f ∧
        (∀ x y, real K x → real K y →
          (W.atPair (u.name f) (k.j x) (k.j y) ↔
            (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y))) ∧
        Pairing K h ∧ Evaluator B h K.empty (K.succ K.one) K.empty U ∧
        p ∈ projected e (segment V G J) ∧ Short.Trace B X f U r p ∧
        q ∈ projected e (segment V G J) ∧ Digital B t₀ D y r p q ∧
        K.AtMost A K.omega ∧ K.sub A (C K) ∧ Short.Free B f q A ∧ (∀ yes x z, real K x → real K z → ¬K.mem x A →
          (sign yes (K.atPair X x z) ↔ AtFull s₀ g t d₀ i yes t₀ D f U y x z)) ∧
        ∀ θ : Formula, ∀ w, real K w →
          (∀ x z, real K x → real K z → θ.holds K.mem
            (data K B.carrier B.edges t₀ D f U y x z w)) →
          ∃ yes x z, real K x ∧ real K z ∧ Certificate.Realized K yes θ w x z ∧
            ¬AtFull s₀ g t d₀ i yes t₀ D f U y x z

theorem signed [Countable V.obj] {Z₀ : (s₀.world g).obj}
    (l : Coded s₀ g A₀ z₀ Z₀) : Signed s₀ g A₀ z₀ Z₀ := by
  obtain ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,h,U,r,p,q,t₀,D,y,A,f₀,j,h₀,eval,hp,im,k,dig,a₀,a₁,fr,m⟩ := l
  let e := checkInclusion s₀.site (s₀.before g)
  let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn t) v)
  have := extension_countable s₀.site (s₀.before g)
  refine ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,h,U,r,p,q,t₀,D,y,A,f₀,j,h₀,eval,hp,im,k,dig,a₀,a₁,fr,?_,?_⟩
  · intro yes x z hx hz nx
    exact (trace_iff B im dig.1 fr yes hx hz nx).trans (at_full s₀ g t d₀ i v yes _ _ _ _ _ _ _)
  intro θ w hw test
  obtain ⟨yes,x,z,hx,hz,a,n⟩ := m θ w hw test
  exact ⟨yes,x,z,hx,hz,a,fun h => n ((can_iff B _ _ _ _ _ _ _ _).mp
    ((at_full s₀ g t d₀ i v yes _ _ _ _ _ _ _).mpr h))⟩

end IU13B1.Tail
