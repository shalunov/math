import IU13BDecodeDirections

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


def Bundle
    (W F : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop)
    (M : ZFCModel.{0}) (C E D U b x h : M.obj) :=
  ∃ a c e o H z t y, a = M.empty ∧ c = M.succ a ∧ e = M.succ c ∧ Ticks M o ∧
    ∃ o', Checked M C o o' ∧ Checked M C h H ∧ Checked M C a z ∧ Checked M C e t ∧
      Checked M C x y ∧ Directions W F M C E D U o' H z t b y

theorem upBundle (a : Machine true W₁) (v : Machine false W₂)
    (M : ZFCModel.{0}) (C E D U b x h : Nat) :
    Up M (fun s => Bundle W₁ W₂ M (s C) (s E) (s D) (s U) (s b) (s x) (s h)) := by
  unfold Bundle
  iterate 8 apply Up.some
  apply Up.both (isZero M 7)
  apply Up.both (isNext M 6 7)
  apply Up.both (isNext M 5 6)
  apply Up.both (upTicks M 4)
  apply Up.some
  apply Up.both (upCheck M (C+9) 5 0)
  apply Up.both (upCheck M (C+9) (h+9) 4)
  apply Up.both (upCheck M (C+9) 8 3)
  apply Up.both (upCheck M (C+9) 6 2)
  apply Up.both (upCheck M (C+9) (x+9) 1)
  exact upDirections a v M (C+9) (E+9) (D+9) (U+9) 0 4 3 2 (b+9) 1

theorem bundle [Countable M.obj] (a : Machine true W₁) (v : Machine false W₂)
    (L : Presentation P) (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (rb : ∀ {G}, ∀ g : Generic P G, real (extension L g) (g.name b)) (hx : real M x) :
    Bundle W₁ W₂ M L.carrier L.edges (M.power L.carrier) U b x h := by
  obtain ⟨o,co⟩ := labels_total M L.carrier M.omega
  obtain ⟨H,ch⟩ := labels_total M L.carrier h
  obtain ⟨z,cz⟩ := labels_total M L.carrier M.empty
  obtain ⟨t,ct⟩ := labels_total M L.carrier (M.succ M.one)
  obtain ⟨y,cy⟩ := labels_total M L.carrier x
  have u : Ticks M M.omega := ⟨M.pred,⟨_,rfl,M.laws.infinity.1.1⟩,fun _ i =>
    ⟨_,rfl,M.laws.infinity.1.2 _ i⟩⟩
  exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,u,_,co,ch,cz,ct,cy,directions a v L ev rb hx co ch cz ct cy⟩

theorem Bundle.correct (a : Machine true W₁) (v : Machine false W₂)
    (hx : real M x) (l : Local M C E D G) (vis : Visible ι I G) (m : p ∈ G)
    (z : Bundle W₁ W₂ M C E D U b x h) : Correct ι I h U b x := by
  obtain ⟨_,_,_,o,_,_,_,_,rfl,rfl,rfl,t,_,co,ch,cz,ct,cy,u⟩ := z
  obtain rfl := only t
  obtain ⟨_,n,k⟩ := l.hit m (u _ (l.valid _ m))
  exact k.elim (Route.correct a l vis m n hx co ch cz ct cy)
    (Route.correct v l vis m n hx co ch cz ct cy)

end IU13B1.Decode
