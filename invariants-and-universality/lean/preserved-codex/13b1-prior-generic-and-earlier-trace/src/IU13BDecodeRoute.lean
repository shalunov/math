import IU13BDecodeGenuine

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


def Correct (ι : Inclusion M N) (I : N.obj) (h U b x : M.obj) :=
  let read := fun k => interpret N I (ι.j k)
  N.atPair (read U) (read b) (ι.j x) ↔ SyntaxTree.Evaluates N N.omega (N.power N.omega)
    (ι.j h) (ι.j M.empty) (ι.j (M.succ M.one)) (ι.j M.empty) (read b) (ι.j x)

theorem Route.correct (mac : Machine yes W₁)
    (h₀ : Local M C E D G) (vis : Visible ι I G) (m : p ∈ G) (n : q ∈ G) (hx : real M x)
    (co : Checked M C M.omega o) (ch : Checked M C h H)
    (cz : Checked M C M.empty z) (ct : Checked M C (M.succ M.one) t)
    (cx : Checked M C x x₀)
    (w : Route W₁ yes M E D p q U o H z t b x₀) : Correct ι I h U b x := by
  obtain ⟨_,rfl,s,j⟩ := w
  have l := signed_value h₀ vis n s
  have f := h₀.valid _ m
  rw [tuple vis m,label vis m f cx] at l
  have e := mac.2.2 _ h₀ vis n j
  let rd := fun k => interpret N I (ι.j k)
  change Answers N yes (rd o) (rd H) (rd z) (rd t) (rd z) (rd b) (rd x₀) at e
  unfold rd at e
  rw [label vis m f co,label vis m f ch,label vis m f cz,label vis m f ct,
    label vis m f cx,ι.natural,answers_iff yes (real_image ι hx)] at e
  cases yes
  · exact iff_of_false l e
  exact iff_of_true l e

def Directions
    (W F : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop)
    (M : ZFCModel.{0}) (C E D U o H z t b x : M.obj) :=
  ∀ p, M.mem p C → Demand M E D p (fun q => Route W true M E D p q U o H z t b x ∨
    Route F false M E D p q U o H z t b x)

theorem upDirections (a : Machine true W₁) (v : Machine false W₂)
    (M : ZFCModel.{0}) (C E D U o H z t b x : Nat) :
    Up M (fun s => Directions W₁ W₂ M (s C) (s E) (s D) (s U)
      (s o) (s H) (s z) (s t) (s b) (s x)) := by
  unfold Directions
  apply Up.all
  · apply Up.guard (atom M 0 (C+1))
    apply upDemand
    exact (upRoute a M (E+3) (D+3) 2 0 (U+3) (o+3) (H+3) (z+3) (t+3) (b+3) (x+3)).either
      (upRoute v M (E+3) (D+3) 2 0 (U+3) (o+3) (H+3) (z+3) (t+3) (b+3) (x+3))
  exact fun _ t _ m _ n => t _ (m C) _ (not_imp.mp n).1

end IU13B1.Decode
