import IU13BTailActive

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


def Forced (X : (s₀.world g).obj) :=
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
      ∃ f h U r p, GraphName B (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) f ∧
        (∀ x y, real K x → real K y →
          (W.atPair (u.name f) (k.j x) (k.j y) ↔
            (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y))) ∧
        Pairing K h ∧ Evaluator B h K.empty (K.succ K.one) K.empty U ∧
        p ∈ projected e (segment V G J) ∧ Short.Trace B X f U r p ∧
        ∀ {H}, ∀ z : Generic (internalOrder o) H, p ∈ H → real (extension B z) (z.name r)

theorem forced (m : Mounted s₀ X Y U H) {Z' : (s₀.world g).obj}
    (l : RealRun.Later s₀ g A₀ z₀ Z') : Forced s₀ g A₀ z₀ Z' := by
  obtain ⟨d,i,d₀,cf,J,t,_,Y,v,u,_,ft,T',B',W',top,σ,event,trace⟩ := over s₀ g A₀ z₀ l
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn t) v)
  obtain ⟨f,f₀⟩ := graph_name B (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R)
  have j := graph_iff s₀ g A₀ z₀ m i d₀ t B u f₀
  obtain ⟨h,h₀⟩ := pairing_exists K
  obtain ⟨U,eval⟩ := evaluator B h K.empty (K.succ K.one) K.empty
  obtain ⟨r,_,_,p,hp,im,r₀⟩ := exact_cone B u (A := Z') (f := f) h₀ eval top σ event
    (fun x y hx hy q => trace x y ((j _ _ hx hy).mp q))
  exact ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,h,U,r,p,f₀,j,h₀,eval,hp,im,r₀⟩

end IU13B1.Tail
