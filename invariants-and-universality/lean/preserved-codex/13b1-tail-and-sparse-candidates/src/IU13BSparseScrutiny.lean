import IU13BSparseFocus
import IU13BSparseCountable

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

def Scrutiny (sys : System V P L T D φ ψ) (A : V.obj) :=
  ∀ l params, ∃ Q R a J, Cut V P V.empty Q ∧ Cut V P (V.succ V.empty) R ∧
    V.mem a V.omegaOne ∧ V.mem V.empty a ∧ ∃ k : Cut V P a J,
      let N := Cross.graph (cut_order sys.iter.orderOn k)
      ∃ f U τ p q r K b B h, TestData N P L a Q R A f U τ p q r K b B l params ∧
        Pairing V h ∧ Evaluator N h V.empty (V.succ V.one) V.empty U ∧
        ∀ θ : Formula, ∀ w, real V w →
          (∀ x y, real V x → real V y →
            θ.holds V.mem (data V N.carrier N.edges r K f U b x y w)) →
          ∃ yes x y, Focus N h r K f U b B q yes θ w x y


theorem scrutiny [Countable V.obj] {sys : System V P L T D φ ψ} (l : ClashAt sys A) :
    Scrutiny sys A := by
  intro k params
  obtain ⟨Q,R,a,J,h₀,h₁,h₂,h₃,u,f,U,τ,p,q,r,K,b,B,h,z,h₄,h₅,s⟩ := l k params
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res⟩ := id z
  obtain ⟨_,_,_,vis⟩ := res.2.2
  exact ⟨Q,R,a,J,h₀,h₁,h₂,h₃,u,f,U,τ,p,q,r,K,b,B,h,z,h₄,h₅,fun _ _ hw v =>
    scrutinize _ (fun g => (vis g).2.2.1) s hw v⟩

end IU13B1.Sparse
