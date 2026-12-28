import IU13BDecodeUp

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


def Query (yes : Bool) : Property :=
  fun M s => Answers M yes (s 0) (s 1) (s 2) (s 3) (s 2) (s 4) (s 5)

def Machine (yes : Bool)
    (W : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop) :=
  Realizes (Query yes) W

theorem machine (yes : Bool) : ∃ W, Machine yes W :=
  (answersP yes 0 1 2 3 2 4 5).2

def vec {A : Type} (o h z t b x : A) :=
  push o (push h (push z (push t (push b (fun _ : Nat => x)))))

def Route (W : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop)
    (yes : Bool) (M : ZFCModel.{0}) (E D p q U o h z t b x : M.obj) :=
  ∃ j, j = rawOrderedName M p b x ∧ Assertion M yes E D q j U ∧
    W M E D q (vec o h z t b x)

theorem upRoute (mac : Machine yes W₁) (M : ZFCModel.{0}) (E D p q U o h z t b x : Nat) :
    Up M (fun s => Route W₁ yes M (s E) (s D) (s p) (s q) (s U) (s o) (s h)
      (s z) (s t) (s b) (s x)) := by
  unfold Route
  apply Up.some
  apply Up.both (upOrdered M 0 (p+1) (b+1) (x+1))
  apply Up.both
  · cases yes
    · exact upOpposes M (E+1) (D+1) (q+1) 0 (U+1)
    exact upAffirms M (E+1) (D+1) (q+1) 0 (U+1)
  apply (mac.1 M (E+1) (D+1) (q+1) (vec (o+1) (h+1) (z+1) (t+1) (b+1) (x+1))).congr
  intro s
  unfold vec
  simp only [compose_push]
  exact Iff.rfl

end IU13B1.Decode
