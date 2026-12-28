import IU13BGuardScriptSyntax

namespace IU13B1.Guard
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

theorem Traced.lift (z : Traced M T' C' E' a' u' K' π v X Y d r l')
    (L : Presentation P) (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (de : Decoded M yes ψ w x y T' C' E' u' K' f' U' a' t₀)
    (ig : Induced M T' C' E' G') (vis : Visible ι I G') (ht : t₀ ∈ G') :
    let S := Stream M l' G'
    let J := Lift M l S
    let rd := fun k => interpret N I (ι.j k)
    Pass M π d r X Y S ∧ Stream M l J = S ∧ LocalFilter M L.carrier L.edges A J ∧
    Transport ι S (SetOf N (rd u')) ∧ Lines M π v l' G' ι (rd a') ∧
    Computes N (ι.j π) (ι.j v) (rd u') (rd a') ∧ Evaluated ι I yes u' K' f' U' a' x y := by
  intro S J rd
  have ev := de.value ig vis ht
  have pass₀ := z.2 N ι I G' ig vis ⟨_,ht⟩ ev.1
  obtain ⟨eq,h⟩ := hull L s pass₀
  obtain ⟨e,k⟩ := z.1 N ι I G' ig vis ⟨_,ht⟩
  exact ⟨pass₀,eq,h,e,k,computes e k,ev⟩

theorem cut_entries [Countable M.obj] (sys : System M P₁ L₁ T₁ D₁ φ ψ)
    (i : M.mem a M.omegaTwo) (c : Cut M P₁ a J)
    (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G) (m : M.mem p J) :
    p ∈ G ↔ ∀ x, M.mem x p → Occurs M G x := by
  refine ⟨fun h _ j => ⟨p,h,j⟩,?_⟩
  obtain ⟨F,h,rfl⟩ := enlarge_filter sys.iter i c g
  intro a₀
  refine ⟨(Supports.entries sys h ((c _).mp m).1).mpr ?_,m⟩
  intro x k
  obtain ⟨q,e,b⟩ := a₀ _ k
  exact ⟨q,e.1,b⟩

end IU13B1.Guard
