import IU13BSparseStages
import IU13BSparseScrutiny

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

def Comparison (A : (s₀.world g).obj) :=
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let b := factor_first z₀
  ∃ d, ∃ i : V.mem a d, ∃ d₀ : V.mem d V.omegaTwo, V.Cofinality V.omegaOne d ∧
    ∃ J, ∃ t : Cut V P d J, ∃ Y, ∃ v : Carrier e J a (segment V G Q) Y,
      let o := tail_order e (cut_order s₀.it.orderOn t) v
      let B := Cross.graph o
      ∃ u : Generic (internalOrder o) (projected e (segment V G J)),
      let W := extension B u
      let j := checkInclusion B u
      FactorTower j A₀ z₀ ∧ ∃ f, GraphName B (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) f ∧
        (∀ x y, real K x → real K y →
          (W.atPair (u.name f) (j.j x) (j.j y) ↔
            (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y))) ∧
        ∀ h, Pairing K h → ∃ U, Evaluator B h K.empty (K.succ K.one) K.empty U ∧
          ∃ p r q t₀ D y H, p ∈ projected e (segment V G J) ∧ Reliable B h p r ∧
            Short.Trace B A f U r p ∧ q ∈ projected e (segment V G J) ∧ Digital B t₀ D y r p q ∧
            K.AtMost H K.omega ∧ K.sub H (C K) ∧ Short.Free B f q H ∧
            (∀ θ : Formula, ∀ w, real K w →
              (∀ x z, real K x → real K z →
                θ.holds K.mem (data K B.carrier B.edges t₀ D f U y x z w)) →
              ∃ yes x z, Focus B h t₀ D f U y H q yes θ w x z ∧
                ¬AtFull s₀ g t d₀ i yes t₀ D f U y x z) ∧
            ∀ P' L' T' D' φ' ψ', ∀ sys : System K P' L' T' D' φ' ψ',
              (AtOne sys A ∧ Scrutiny sys A) ∨
              (Apart sys B A h p f r ∧ ¬AtOne sys A ∧
                ∀ B₀ : Presentation (tripleOrder A₀), ¬TripleEvent K A₀ z₀ B₀ A)


theorem compare_stages [Countable V.obj] {X₀ : (s₀.world g).obj}
    (s : Analysis s₀ g A₀ z₀ X₀) : Comparison s₀ g A₀ z₀ X₀ := by
  obtain ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,f₀,j,all⟩ := s
  have := extension_countable s₀.site (s₀.before g)
  refine ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,f₀,j,?_⟩
  intro h k
  obtain ⟨U,ev,p,r,q,t₀,D,y,A,hp,a,tr,m,dig,a₀,a₁,fr,c,test⟩ := all h k
  refine ⟨U,ev,p,r,q,t₀,D,y,A,hp,a,tr,m,dig,a₀,a₁,fr,?_,?_⟩
  · intro θ w hw schema
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,vis⟩ := dig.2
    obtain ⟨φ,e⟩ := certifies (s₀.world g) θ
    obtain ⟨yes,x,z,hit,bad⟩ := c φ w hw (fun x z hx hz =>
      e.1 _ ⟨schema _ _ hx hz,_,screen _ (fun b => (vis b).2.2.1)⟩)
    exact ⟨yes,x,z,focus _ e hit,bad⟩
  intro P' L' T' D' φ' ψ' sys
  exact (test P' L' T' D' φ' ψ' sys).imp_left (fun b => ⟨b.1,scrutiny b.2⟩)

end IU13B1.Sparse
