import IU13BGuardPermit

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

theorem hit {J : M.obj → Prop} (z : Local M C E D G) (m : M.Map l M.omega A)
    (hp : p ∈ G) (h : Need M M.omega E D l p J) :
    ∃ i ∈ Stream M l G, J i := by
  obtain ⟨q,hq,i,hi,⟨x,d,e⟩,a⟩ := z.hit hp h
  exact ⟨i,⟨hi,(map_at m d).symm ▸ z.up _ hq _ e⟩,a⟩

theorem serve (z : Local M C E D G) (m : M.Map l M.omega A)
    (hp : p ∈ G) (h : Gate M M.omega E D l X Y d r p)
    (hi : i ∈ Stream M l G) :
    ∃ q ∈ G, M.atPair E q p ∧ On M E l q i ∧ Jobs M M.omega E D l X Y q i := by
  obtain ⟨q,hq,a,b⟩ := z.dir _ hp _ hi.2
  have e : On M E l q i := ⟨_,(m.2 _ hi.1).2,b⟩
  exact ⟨q,hq,a,e,h.2.2 _ a _ hi.1 e⟩

theorem Permit.pass (z : Local M C E D G) (m : M.Map l M.omega A)
    (hp : p ∈ G) (k : Visible ι I G)
    (a : N.mem (interpret N I (ι.j t)) (interpret N I (ι.j K)))
    (h : Permit M M.omega C E D l X Y d r t K)
    (by₀ : Binary M π v Y) (br : Binary M π u r) (hd : real M d) :
    Pass M π d u X v (Stream M l G) := by
  obtain ⟨q,hq,y|y⟩ := z.hit hp (h _ (z.valid _ hp))
  · exact (no_value z k hq y a).elim
  obtain ⟨n,mn,_⟩ := hit z m hq y.1
  refine ⟨?_,⟨n,mn⟩,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,_,_,_,v₀,_⟩ := serve z m hq y hi
    exact ⟨hi.1,v₀⟩
  · intro i hi j hj x ij
    obtain ⟨_,w,_,_,_,e⟩ := serve z m hq y hi
    obtain ⟨_,s,rfl⟩ := hit z m w ((e _ hj).1 x ((by₀ _ _ hi.1 hj).mpr ij))
    exact s
  · intro i hi j hj
    obtain ⟨b,hb,eq,⟨u₀,d₀,b₀⟩,_⟩ := serve z m hq y hi
    obtain ⟨c,hc,e,f⟩ := z.dir _ hb _ hj.2
    have g := y.2.2 _ (z.order.2.2 _ _ _ e eq) _ hi.1 ⟨u₀,d₀,z.order.2.2 _ _ _ e b₀⟩
    obtain ⟨s,hs,i₀,j₀⟩ := hit z m hc ((g.2 _ hj.1).2 ⟨_,(m.2 _ hj.1).2,f⟩)
    exact ⟨s,hs,(by₀ _ _ hs.1 hi.1).mp i₀,(by₀ _ _ hs.1 hj.1).mp j₀⟩
  intro i hi
  obtain ⟨s,hs,p⟩ := hit z m hq (y.2.1 _ hi)
  exact ⟨s,hs,(br _ _ ((M.laws.power_spec _ _).mp hd _ hi) hs.1).mp p⟩

end IU13B1.Guard
