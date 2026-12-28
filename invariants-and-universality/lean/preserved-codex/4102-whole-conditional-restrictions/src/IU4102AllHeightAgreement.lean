import IU4102CommonAgreement
import IU4102AllHeightWindows
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

set_option maxHeartbeats 1600000 in
/-- The single-diagram part of the printed canonization argument at every
positive countable height. The cut graph is the very same graph that
supplies the independent disagreements and the physical passages. -/
theorem allHeightAgreement (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P A G K M X B F' R Y q O t p S I z o e N h u v D,
      ladder w a L ∧ tower w a L C E Q ∧
      FixedDiagram w a L C E Q W P A G K M X B F' R Y q O ∧
      Presentation w X O R a Q S p ∧ PrefixGeometry Q a S ∧ Attained Q S a ∧
      graph t (el X) (cls (el X) (meet R a)) ∧
      (∀ x Z, val t x Z → rawClass X R a x Z) ∧
      PairNumbering w I z o ∧ ColumnBank w a I z o e N ∧
      PhysicalChart w a I z o N X h ∧ StreamProduct w u v ∧
      (∀ θ F₀, ord θ → MapList X R a θ F₀ →
        ∃ T j U, ObserverPassages w a L W X O R B E I z o N θ F₀ t T D h u v j ∧
          ObserverDisagreement w a L W X O R B E I z o N θ F₀ t T D h u v j ∧
          DiagramTests w I z o N X U ∧ CommonAgreement X R t F₀ j w U ∧
          ∀ k, k ∈ a → ∃ S' g l r,
            (∀ m, m ∈ S' ↔ m ∈ w ∧ HeadMask w I z o N k m) ∧
            IndependentChart w X h u v S' g l r ∧ ResidualVector w F₀ t j k l r) := by
  obtain ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,z',I',N',z₀,i₁,i₂,i₃,t,_,p,S,I,z,o,D,e,N,h,u,v,
    lad,tw,_,zz,tr,data,plan,read,_,_,_,_,present,geometry,attained,gt,rt,_,_,num,_,_,
    bank,chart,prod,get,_,_⟩ := allHeightWindows H hw ad ha pa cnt
  have raw : RawObservations w a X O I' N' z₀ i₁ i₂ i₃ := ⟨plan,data.basis,read⟩
  refine ⟨L,C,E,Q,W,P,A,G,K,M,X,B,F',R,Y,q,O,t,p,S,I,z,o,e,N,h,u,v,D,lad,tw,data,
    present,geometry,attained,gt,rt,num,bank,chart,prod,?_⟩
  intro θ F₀ ht ls
  obtain ⟨_,_,T,j,_,_,dis,_,_,pass⟩ := get θ F₀ ht ls
  obtain ⟨U,tests,agree⟩ :=
    dis.commonAgreement H hw ad ha cnt data lad tw raw zz tr num bank chart prod ht ls gt rt
  exact ⟨T,j,U,pass,dis,tests,agree,fun _ ka =>
    dis.independentVector H hw ad ha data lad tw num bank chart ht ls gt rt ka⟩

#print axioms allHeightAgreement
end IU4102.Native
