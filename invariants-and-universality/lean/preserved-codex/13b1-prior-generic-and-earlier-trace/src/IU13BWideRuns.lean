import IU13BWideSame

namespace IU13B1.Wide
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

open IU13B1.Guard IU13B1.Decode
variable {ξ ζ : Formula}


def Runs (L : Presentation P) (h l t K f U b τ C' E' T' u' a' t₀ U' x y : M.obj)
    (yes : Bool) :=
  ∃ A' l', M.Map l' M.omega A' ∧
    (∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z, Induced M T' C' E' Z →
      Visible ι I Z → t₀ ∈ Z → Correct ι I h U' a' x) ∧
    ∀ {G}, ∀ g : Generic P G, ∀ W Z, Induced M T' C' E' Z →
      Visible (checkInclusion L g) (g.name W) Z → t₀ ∈ Z →
      let rd := fun a => g.name (translated L W a)
      (SlotsAgree M l l' G Z ↔ rd u' = g.name t) ∧
      (SlotsAgree M l l' G Z → g.mem (g.name t) (g.name K) ∧ rd a' = g.name b ∧
        rd a' = g.name τ ∧
        ((extension L g).atPair (g.name f) (check L g x) (check L g y) →
          Ask L g yes t K f U b x y ∧ Can M yes L.carrier L.edges t K f U b x y))

theorem runs [Countable M.obj] (a : Display L l h d r X Y v n t K b)
    (dig : Digital L t K b τ p q) (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (key : Key M h v X Y d r n w₁) (co : Compiled M θ ξ) (st : Stamped M ξ ζ h w₁ w)
    (hx : real M x) (de : Decoded M yes ζ w x y T' C' E' u' K' f' U' a' t₀) :
    Decoded M yes θ w₁ x y T' C' E' u' K' f' U' a' t₀ ∧
    Runs L h l t K f U b τ C' E' T' u' a' t₀ U' x y yes := by
  obtain ⟨d₀,z⟩ := st.2 _ _ _ _ _ _ _ _ _ _ _ _ hx de
  obtain ⟨d₁,A',l',m,u,e⟩ := co.obtain_trace a.1 key a.2.2.1 d₀
  refine ⟨d₁,A',l',m,z,?_⟩
  intro G g W Z j vis ht rd
  obtain ⟨t₁,t₂⟩ := a.same u d₀ g j vis ht (e _ _ _ _ j vis ht)
  refine ⟨t₁.trans (by unfold rd;rw [name_translated];exact Iff.rfl),?_⟩
  intro s
  obtain ⟨k,i⟩ := t₂ s
  have eq : rd a' = g.name b := (name_translated L g W a').trans i
  exact ⟨k,eq,eq.trans ((dig.1.2 _ g).2 k).2,
    st.transfer hx de L ev g j vis ht (a.2.2.2.2.2 g).2.1.1 i k⟩

end IU13B1.Wide
