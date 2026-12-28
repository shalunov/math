import IU13BDecodeStamp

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


theorem stamp (w₀ : Words M h r w) (θ : Formula) : ∃ ψ, Stamped M θ ψ h r w := by
  obtain ⟨c,v,a⟩ := w₀
  obtain ⟨W,l⟩ := machine true
  obtain ⟨F,m⟩ := machine false
  obtain ⟨φ,j,k⟩ := upStamp l m M
  refine ⟨ex (both (IU11121.Extension.rename rebase θ) (ex φ)),?_,?_⟩
  · intro P _ L t K f U b x y hx ev re q
    let s := data M L.carrier L.edges t K f U b x y w
    apply (holds_ex _ s _).mpr
    refine ⟨r,(holds_both _ _ _ _).mpr ⟨?_,(holds_ex _ _ _).mpr ?_⟩⟩
    · rw [renamed]
      unfold s
      rw [data_rebase]
      exact q
    have u : Ticks M M.omega := ⟨M.pred,⟨_,rfl,M.laws.infinity.1.1⟩,fun _ i =>
      ⟨_,rfl,M.laws.infinity.1.2 _ i⟩⟩
    exact ⟨M.power L.carrier,(j _).mpr ⟨_,_,_,u,v,a,bundle l m L ev re hx⟩⟩
  intro yes x y T C E t K f U b p hx d
  obtain ⟨tr,n,o,i,i',i₀,c₀,e,h',y₀,u,z,z',p₀,s,g,d'⟩ := d
  have ins : Inside M T (data M C E t K f U b x y w) := by
    rintro (_|_|_|_|_|_|_|_|_|_)
    · exact z'
    · exact z
    · exact u
    · exact y₀
    · exact h'
    · exact e
    · exact c₀
    · exact i
    · exact i'
    exact i₀
  obtain ⟨r',hr,pr⟩ := (sat_ex _ _ _ _).mp s
  obtain ⟨a',k'⟩ := (sat_both _ _ _ _ _).mp pr
  obtain ⟨D,hD,q⟩ := (sat_ex _ _ _ _).mp k'
  have t' : Stamp W F M C E D U b x w r' := k T tr _ (extend (extend ins hr) hD) q
  obtain ⟨_,_,_,ti,b₁,z₁,cert⟩ := t'
  obtain rfl := only ti
  obtain ⟨rfl,rfl⟩ := v.unique b₁
  obtain rfl := a.eq z₁
  rw [restrict_sat,data_rebase] at a'
  refine ⟨⟨tr,n,o,i,i',hr,c₀,e,h',y₀,u,z,z',p₀,a',g,d'⟩,?_⟩
  intro N ι I G ig vis ip
  exact cert.correct l m hx (ig.localize g (tr _ hD)) vis ip

end IU13B1.Decode
