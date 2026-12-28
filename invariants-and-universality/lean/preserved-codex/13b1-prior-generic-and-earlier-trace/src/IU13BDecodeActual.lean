import IU13BDecodeBridge

namespace IU13B1.Decode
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
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}
variable {Z : M.obj}
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

open IU13B1.Guard IU13B1.Bound
variable {ξ : Formula}
variable {W₁ W₂ : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop}


theorem actual [Countable M.obj] (sys : System M P₁ L₁ T₁ D₁ φ ψ)
    (ready : Scrutiny sys A) (l : List Formula) :
    ∃ Q R a J, Cut M P₁ M.empty Q ∧ Cut M P₁ (M.succ M.empty) R ∧
    M.mem a M.omegaOne ∧ M.mem M.empty a ∧ ∃ k : Cut M P₁ a J,
      let L := Cross.graph (cut_order sys.iter.orderOn k)
      ∃ f U τ p q t K b B h H A₀ U₀ f₀ l₁ π d r v X Y Z n₀ w w',
        TestData L P₁ L₁ a Q R A f U τ p q t K b B l [] ∧
        Pairing M h ∧ Evaluator L h M.empty (M.succ M.one) M.empty U ∧
        Setup L H A₀ U₀ f₀ a l₁ π τ d r v X Y Z l ∧
        TraceName.Resolved L A₀ l₁ π τ d r v X Y p q t K b ∧
        M.mem n₀ M.omega ∧ M.app l₁ n₀ = p ∧ real M w ∧ Key M π v X Y d r n₀ w ∧
        Standards L π v b t ∧ real M w' ∧ Words M h w w' ∧
        ∀ θ : Formula, ∃ ξ ζ, Compiled M θ ξ ∧ Stamped M ξ ζ h w w' ∧
          ((∀ x y, real M x → real M y →
             θ.holds M.mem (data M L.carrier L.edges t K f U b x y w)) →
           ∃ yes x y, Focus L h t K f U b B q yes ζ w' x y ∧
           (∃ l₂ π₀ v₀, Supports.Aligned L h t K f U b τ q l₂ π₀ v₀ x y (!yes)) ∧
           ∀ T' C' E' u' K' f' U' b' t', Decoded M yes ζ w' x y T' C' E' u' K' f' U' b' t' →
             Decoded M yes θ w x y T' C' E' u' K' f' U' b' t' ∧
             Covers L A₀ l₁ p b t K τ C' E' T' u' K' f' U' b' t' x y π v X Y d r yes ∧
             Bridge L h t K f U b τ l₁ C' E' T' u' b' t' U' x y yes) := by
  obtain ⟨Q,R,a,J,e,z,i,n,k,f,U,τ,p,q,t,K,b,B,h,data',ph,ev,_,ask⟩ := focused sys ready l
  obtain ⟨_,_,_,_,_,_,_,H,A₀,U₀,f₀,l₁,π,d,r,v,X,Y,Z,s,_,_,res⟩ := id data'
  obtain ⟨n₀,w,hn,y₀,rw,c,j,m⟩ := anchor _ s res
  obtain ⟨w',hw,ad⟩ := words rw ph
  obtain ⟨_,_,_,vis⟩ := res.2.2
  refine ⟨Q,R,a,J,e,z,i,n,k,f,U,τ,p,q,t,K,b,B,h,H,A₀,U₀,f₀,l₁,π,d,r,v,X,Y,Z,n₀,w,w',
    data',ph,ev,s,res,hn,y₀,rw,c,m,hw,ad,?_⟩
  intro θ
  obtain ⟨ξ,pr⟩ := Guard.compile M θ
  obtain ⟨ζ,st⟩ := stamp ad ξ
  refine ⟨ξ,ζ,pr,st,?_⟩
  intro ok
  obtain ⟨yes,x,y,a',u'⟩ := ask _ _ hw (fun x y hx hy =>
    st.1 _ _ _ _ _ _ _ _ hx ev (fun g => (vis g).2.2.1) (pr.1 _ (ok x y hx hy) ⟨_,j⟩))
  refine ⟨yes,x,y,a',u',?_⟩
  intro T' C' E' u' K' f' U' b' t' d'
  obtain ⟨de,cv⟩ := covers sys (M.laws.omegaTwo_spec.1.1.1 _ M.laws.omegaTwo_spec.2.1 _ i)
    k _ s res c y₀ pr (st.read a'.1 d').1
  exact ⟨de,cv,bridge st a'.1 d' _ ev res cv⟩

end IU13B1.Decode
