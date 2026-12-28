import IU13BDecodePack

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


def Stamp
    (W F : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop)
    (M : ZFCModel.{0}) (C E D U b x w r : M.obj) :=
  ∃ o c h, Ticks M o ∧ Mix M o w r c ∧ Address M o c h ∧ Bundle W F M C E D U b x h

def Words (M : ZFCModel.{0}) (h r w : M.obj) :=
  ∃ c, Mix M M.omega w r c ∧ Address M M.omega c h

def Stamped (M : ZFCModel.{0}) (θ ψ : Formula) (h r w : M.obj) :=
  (∀ {P : IU11121.Forcing.Order M.toSets} [Countable M.obj] (L : Presentation P)
    (t K f U b x y : M.obj), real M x → Evaluator L h M.empty (M.succ M.one) M.empty U →
    (∀ {G}, ∀ g : Generic P G, real (extension L g) (g.name b)) →
    θ.holds M.mem (data M L.carrier L.edges t K f U b x y r) →
    ψ.holds M.mem (data M L.carrier L.edges t K f U b x y w)) ∧
  ∀ yes x y T C E t K f U b p, real M x → Decoded M yes ψ w x y T C E t K f U b p →
    Decoded M yes θ r x y T C E t K f U b p ∧
      ∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I G,
        Induced M T C E G → Visible ι I G → p ∈ G → Correct ι I h U b x

theorem upStamp (a : Machine true W₁) (v : Machine false W₂) (M : ZFCModel.{0}) :
    Up M (fun s => Stamp W₁ W₂ M (s 8) (s 7) (s 0) (s 3) (s 2) (s 9) (s 11) (s 1)) := by
  unfold Stamp
  iterate 3 apply Up.some
  exact (upTicks M 2).both ((upMix M 2 14 4 1).both ((upAddress M 2 1 0).both
    (upBundle a v M 11 10 3 6 5 12 0)))

theorem words (hr : real M r) (a : Pairing M h) : ∃ w, real M w ∧ Words M h r w := by
  obtain ⟨c,hc,e⟩ := address a
  obtain ⟨w,hw,k⟩ := mix hr hc
  exact ⟨w,hw,_,k,e⟩

end IU13B1.Decode
