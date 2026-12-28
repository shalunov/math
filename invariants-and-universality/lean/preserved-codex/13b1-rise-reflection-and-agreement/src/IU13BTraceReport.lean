import IU13BTraceTrue
import IU13BCertMatrix

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

def AtOne (sys : System M S L₀ T D φ ψ) (A : M.obj) :=
  ∃ Q R J, Cut M S M.empty Q ∧ Cut M S (M.succ M.empty) R ∧
  ∃ c : Cut M S M.omegaOne J,
    let N := Cross.graph (cut_order sys.iter.orderOn c)
    ∃ f, BaseGraph N Q R f ∧
    ∃ G, ∃ g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G,
      let E := extension N g
      ∃ t b W, (∀ U, E.mem U t ↔ CantorOpen E U) ∧ Generated E (E.power E.omega) t b ∧
        E.mem W b ∧ ∀ x y, real M x → real M y →
          E.atPair (g.name f) (check N g x) (check N g y) →
          (E.mem (check N g x) W ↔ M.atPair A x y)

def Mismatch (N : Presentation P) (r K f U b : M.obj) :=
  ∀ θ : Formula, ∀ w, real M w →
    (∀ x y, real M x → real M y → θ.holds M.mem (data M N.carrier N.edges r K f U b x y w)) →
    ∃ yes x y, real M x ∧ real M y ∧ Certificate.Realized M yes θ w x y ∧
      ¬∃ G, ∃ g : Generic P G, Ask N g yes r K f U b x y

def Rogue (sys : System M S L₀ T D φ ψ) (A : M.obj) :=
  ∀ l params, ∃ Q R a V, Cut M S M.empty Q ∧ Cut M S (M.succ M.empty) R ∧
    M.mem a M.omegaOne ∧ M.mem M.empty a ∧ ∃ k : Cut M S a V,
      let O := Cross.graph (cut_order sys.iter.orderOn k)
      ∃ f U τ p q t K y B, TestData O S L₀ a Q R A f U τ p q t K y B l params ∧
        Mismatch O t K f U y

theorem local_reports [Countable M.obj] (sys : System M S L₀ T D φ ψ)
    (top : ∀ V, M.mem V H ↔ CantorOpen M V)
    (sigma : Generated M (M.power M.omega) H C)
    (prod : M.Product (M.power M.omega) (M.power M.omega) X)
    (sec : Sections M (M.power M.omega) C A) (co : complement M X A Z)
    (fail : ¬(SigmaTwo M A ∧ SigmaTwo M Z)) (one : AtOne sys A) : Rogue sys A := by
  obtain ⟨Q,R,J,c,u,k,f,f₀,G,g,t,b,W,v,s,m,j⟩ := one
  intro l params
  obtain ⟨a,V,i,n,k₀,r,U,τ,p,q,t',K,y,B,_,test⟩ :=
    shorten_from_one sys k (Cross.graph _) g c u v s m f₀ j l params
  refine ⟨Q,R,a,V,c,u,i,n,k₀,r,U,τ,p,q,t',K,y,B,test,?_⟩
  obtain ⟨_,_,tr,rd,h,e,fr,_⟩ := test
  intro θ w hw schema
  exact Certificate.discrepancy _ tr rd fr top sigma prod sec co h e hw schema fail

end IU13B1.TraceName
