import IU13BSparseSeparate
import IU13BSparseLater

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


def Bound (X : (s₀.world g).obj) :=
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
      ∃ f, GraphName B (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) f ∧
        (∀ x y, real K x → real K y →
          (W.atPair (u.name f) (k.j x) (k.j y) ↔
            (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y))) ∧
        ∀ h, Pairing K h → ∀ U, Evaluator B h K.empty (K.succ K.one) K.empty U →
          ∃ p r, p ∈ projected e (segment V G J) ∧ Reliable B h p r ∧ Short.Trace B X f U r p

theorem bound (m : Mounted s₀ X Y U H) {X₀ : (s₀.world g).obj}
    (l : RealRun.Later s₀ g A₀ z₀ X₀) : Bound s₀ g A₀ z₀ X₀ := by
  obtain ⟨d,i,d₀,cf,J,t,_,Y,v,u,_,ft,T',B',W',top,σ,event,trace⟩ := over s₀ g A₀ z₀ l
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn t) v)
  obtain ⟨f,f₀⟩ := graph_name B (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R)
  have j := graph_iff s₀ g A₀ z₀ m i d₀ t B u f₀
  refine ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,f₀,j,?_⟩
  intro h pair U ev
  obtain ⟨r,b,k⟩ := admits B u pair top σ event
  have y : Signal B u X₀ f U r := by
    refine ⟨b.1,?_⟩
    intro x y hx hy p
    exact (ev u _ _ b.1 (real_image (checkInclusion B u) hx)).trans
      ((SyntaxTree.eval_iff b.2.1 k).trans (trace _ _ ((j _ _ hx hy).mp p)))
  obtain ⟨p,hp,w,z⟩ := sustained B u y b
  exact ⟨p,r,hp,w,z⟩

end IU13B1.Sparse
