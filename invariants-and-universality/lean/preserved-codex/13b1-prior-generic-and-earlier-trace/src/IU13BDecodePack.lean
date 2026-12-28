import IU13BDecodeBundle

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


def Pack
    (W F : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop)
    (M : ZFCModel.{0}) (C E U b x w r : M.obj) :=
  ∃ o c h D, Ticks M o ∧ Mix M o w r c ∧ Address M o c h ∧ Bundle W F M C E D U b x h

theorem upPack (a : Machine true W₁) (v : Machine false W₂)
    (M : ZFCModel.{0}) (C E U b x w r : Nat) :
    Up M (fun s => Pack W₁ W₂ M (s C) (s E) (s U) (s b) (s x) (s w) (s r)) := by
  unfold Pack
  iterate 4 apply Up.some
  exact (upTicks M 3).both ((upMix M 3 (w+4) (r+4) 2).both ((upAddress M 3 2 1).both
    (upBundle a v M (C+4) (E+4) 0 (U+4) (b+4) (x+4) 1)))

def rebase (i : Nat) := if i < 9 then i+1 else 0

theorem data_rebase (M : ZFCModel.{0}) (C E t K f U b x y w r : M.obj) :
    push r (data M C E t K f U b x y w) ∘ rebase = data M C E t K f U b x y r := by
  funext i
  rcases i with _|_|_|_|_|_|_|_|_|i
  all_goals rfl

theorem restrict_sat (M : ZFCModel.{0}) (T : M.obj) (s : Env M) (r : Nat → Nat) (φ : Formula) :
    Sat M T M.mem s (IU11121.Extension.rename r φ) ↔ Sat M T M.mem (s ∘ r) φ := by
  induction φ generalizing s r with
  | eq | mem | bot => exact Iff.rfl
  | imp _ _ h k => exact imp_congr (h _ _) (k _ _)
  | all p ih =>
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    apply (ih (push x s) _).trans
    rw [show push x s ∘ push 0 (fun i => r i+1) = push x (s ∘ r) from by
      funext i; cases i <;> rfl]

end IU13B1.Decode
