import IU13BTailReader
import IU13BTailFreedom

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


def Coded (X : (s₀.world g).obj) :=
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let b := factor_first z₀
  ∃ d, V.mem a d ∧ V.mem d V.omegaTwo ∧ V.Cofinality V.omegaOne d ∧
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
        K.AtMost A K.omega ∧ K.sub A (C K) ∧ Short.Free B f q A ∧ Mismatch B t₀ D f U y

theorem coded [Countable V.obj] (sys : System V P L T D φ ψ) (m : Mounted s₀ X Y U H)
    {X₀ Y₀ P₀ T₀ C' : (s₀.world g).obj}
    (top : ∀ r, (s₀.world g).mem r T₀ ↔ CantorOpen (s₀.world g) r)
    (sigma : Generated (s₀.world g) (C (s₀.world g)) T₀ C')
    (prod : (s₀.world g).Product (C (s₀.world g)) (C (s₀.world g)) P₀)
    (sec : Sections (s₀.world g) (C (s₀.world g)) C' X₀)
    (co : complement (s₀.world g) P₀ X₀ Y₀)
    (l : RealRun.Later s₀ g A₀ z₀ X₀)
    (fail : ¬(SigmaTwo (s₀.world g) X₀ ∧ SigmaTwo (s₀.world g) Y₀)) :
    Coded s₀ g A₀ z₀ X₀ := by
  obtain ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,h,U,r,p,f₀,j,h₀,eval,hp,im,r₀⟩ := forced s₀ g A₀ z₀ m l
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have c : Cut V J a Q := fun x => ⟨fun z =>
    ⟨cut_inside s₀.left t (o.1 _ i) _ z,((s₀.left _).mp z).2⟩,fun z =>
      (s₀.left _).mpr ⟨((t _).mp z.1).1,z.2⟩⟩
  let e := checkInclusion s₀.site (s₀.before g)
  let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn t) v)
  have s := (segment_twice (G := G) s₀.left t (o.1 _ i)).symm
  obtain ⟨q,k,t₀,D,y,dig⟩ := quotient_reader sys d₀ t s₀.here c s₀.site (s₀.before g)
    (segment_generic sys.iter d₀ t g) s v B u hp r₀
  obtain ⟨A,a₀,a₁,fr⟩ := freedom s₀ g A₀ z₀ m o i t v B f₀ (u.valid _ k)
  refine ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,h,U,r,p,q,t₀,D,y,A,f₀,j,h₀,eval,hp,im,k,dig,a₀,a₁,fr,?_⟩
  have := extension_countable s₀.site (s₀.before g)
  intro θ w hw schema
  exact Short.Certificate.discrepancy B im dig.1 fr top sigma prod sec co a₀ a₁ hw schema fail

end IU13B1.Tail
