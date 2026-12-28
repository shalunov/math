import IU13BSparseMismatch
import IU13BSparseOmegaOne

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


def ClashAt (sys : System V P L T D φ ψ) (A : V.obj) :=
  ∀ l params, ∃ Q R a J, Cut V P V.empty Q ∧ Cut V P (V.succ V.empty) R ∧
    V.mem a V.omegaOne ∧ V.mem V.empty a ∧ ∃ k : Cut V P a J,
      let N := Cross.graph (cut_order sys.iter.orderOn k)
      ∃ f U τ p q r K b B h, TestData N P L a Q R A f U τ p q r K b B l params ∧
        Pairing V h ∧ Evaluator N h V.empty (V.succ V.one) V.empty U ∧
        ∀ θ : Formula, ∀ w, real V w →
          (∀ x y, real V x → real V y →
            θ.holds V.mem (data V N.carrier N.edges r K f U b x y w)) →
          ∃ yes x y, Collision N h r K f U b B q yes θ w x y

theorem clash_at [Countable V.obj] (sys : System V P L T D φ ψ)
    (top : ∀ W, V.mem W t ↔ CantorOpen V W)
    (sigma : Generated V (C V) t B) (prod : V.Product (C V) (C V) X)
    (sec : Sections V (C V) B A) (co : complement V X A Y)
    (fail : ¬(SigmaTwo V A ∧ SigmaTwo V Y)) (one : AtOne sys A) : ClashAt sys A := by
  obtain ⟨Q,R,J,c,u,k,f,f₀,G,g,t',b,W,h,s,i,j⟩ := one
  intro l params
  obtain ⟨a,V',i,n,k₀,r,U,τ,p,q,t₀,K,y,B',_,test⟩ :=
    shorten_from_one sys k (Cross.graph _) g c u h s i f₀ j l params
  obtain ⟨_,⟨h₀,h₁,h₂⟩,tr,rd,cnt,sub,fr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res⟩ := id test
  obtain ⟨_,_,_,vis⟩ := res.2.2
  refine ⟨Q,R,a,V',c,u,i,n,k₀,r,U,τ,p,q,t₀,K,y,B',h₀,test,h₁,h₂,?_⟩
  intro θ w hw schema
  obtain ⟨yes,x,z,hx,hz,nx,v,bad⟩ :=
    outside _ tr rd fr top sigma prod sec co cnt sub hw schema fail
  exact ⟨yes,x,z,collision _ rd fr h₂ (fun u => (vis u).2.2.1) hx hz nx v bad⟩

end IU13B1.Sparse
