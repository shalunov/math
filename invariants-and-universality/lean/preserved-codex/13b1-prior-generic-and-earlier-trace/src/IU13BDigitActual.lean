import IU13BDigitTranslated

namespace IU13B1.Digit
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open IU13B2.Dyadic.InternalTree.Construction InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}

theorem actual [Countable M.obj] (sys : System M P₁ L₁ T₁ D₁ φ ψ)
    (ready : Scrutiny sys A) (l : List Formula) :
    ∃ Q R a J, Cut M P₁ M.empty Q ∧ Cut M P₁ (M.succ M.empty) R ∧
    M.mem a M.omegaOne ∧ M.mem M.empty a ∧ ∃ k : Cut M P₁ a J,
      let L := Cross.graph (cut_order sys.iter.orderOn k)
      ∃ f U τ p q t K b B h π v w, TestData L P₁ L₁ a Q R A f U τ p q t K b B l [] ∧
        Pairing M h ∧ Evaluator L h M.empty (M.succ M.one) M.empty U ∧
        Chosen L b t π v w ∧
        ∀ θ : Formula, ∃ ξ, Program M θ ξ ∧
          ((∀ x y, real M x → real M y →
             θ.holds M.mem (data M L.carrier L.edges t K f U b x y w)) →
           ∃ yes x y, Focus L h t K f U b B q yes ξ w x y ∧
           (∃ d π₀ v₀, Supports.Aligned L h t K f U b τ q d π₀ v₀ x y (!yes)) ∧
           ∀ T C E r K' f' U' b' t', Decoded M yes ξ w x y T C E r K' f' U' b' t' →
              Decoded M yes θ w x y T C E r K' f' U' b' t' ∧
                ∃ A' d', M.Map d' M.omega A' ∧ Readback M T C E b' r π v d') := by
  obtain ⟨Q,R,a,J,e,z,i,n,k,f,U,τ,p,q,t,K,b,B,h,data',ph,ev,_,ask⟩ := focused sys ready l
  obtain ⟨π,v,w,k'⟩ := choose _ data'
  refine ⟨Q,R,a,J,e,z,i,n,k,f,U,τ,p,q,t,K,b,B,h,π,v,w,data',ph,ev,k',?_⟩
  intro θ
  obtain ⟨ξ,pr,full⟩ := k'.expand θ
  refine ⟨ξ,pr,?_⟩
  intro ok
  obtain ⟨yes,x,y,a',u'⟩ := ask _ _ k'.2.1 (fun _ _ r s => full _ _ _ _ _ (ok _ _ r s))
  exact ⟨yes,x,y,a',u',fun _ _ _ _ _ _ _ _ _ d' => k'.recover pr d'⟩

end IU13B1.Digit
