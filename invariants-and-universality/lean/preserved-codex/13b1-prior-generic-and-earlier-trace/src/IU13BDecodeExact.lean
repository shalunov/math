import IU13BDecodeCertified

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


theorem Stamped.read (s : Stamped M θ ψ h r w) (hx : real M x)
    (d : Decoded M yes ψ w x y T C E t K f U b p) :
    Decoded M yes θ r x y T C E t K f U b p ∧
      ∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I G,
        Induced M T C E G → Visible ι I G → p ∈ G →
          Correct ι I h U b x ∧ sign yes (SyntaxTree.Evaluates N N.omega (N.power N.omega)
            (ι.j h) (ι.j M.empty) (ι.j (M.succ M.one)) (ι.j M.empty)
            (interpret N I (ι.j b)) (ι.j x)) := by
  obtain ⟨e,m⟩ := s.2 _ _ _ _ _ _ _ _ _ _ _ _ hx d
  refine ⟨e,?_⟩
  intro N ι I G z v i
  have eq := m N ι I G z v i
  exact ⟨eq,Eq.mp (congrArg (sign yes) (propext eq)) (d.value z v i).2.2⟩

theorem Stamped.transfer [Countable M.obj] (s : Stamped M θ ψ h r w) (hx : real M x)
    (d : Decoded M yes ψ w x y T' C' E' u' K' f' U' a' t₀)
    (L : Presentation P) (ev : Evaluator L h M.empty (M.succ M.one) M.empty U)
    (g : Generic P G) (ig : Induced M T' C' E' G') {F' : (extension L g).obj}
    (vis : Visible (checkInclusion L g) F' G') (ht : t₀ ∈ G')
    (rb : real (extension L g) (g.name b))
    (eq : interpret (extension L g) F' ((checkInclusion L g).j a') = g.name b)
    (kt : g.mem (g.name t) (g.name K))
    (fg : (extension L g).atPair (g.name f) (check L g x) (check L g y)) :
    Ask L g yes t K f U b x y ∧ Can M yes L.carrier L.edges t K f U b x y := by
  obtain ⟨_,m⟩ := s.read hx d
  have ok := (m _ _ _ _ ig vis ht).2
  rw [eq] at ok
  have test := ev g _ _ rb (real_image (checkInclusion L g) hx)
  have ask : Ask L g yes t K f U b x y :=
    ⟨kt,fg,Eq.mpr (congrArg (sign yes) (propext test)) ok⟩
  exact ⟨ask,(can_iff L _ _ _ _ _ _ _ _).mpr ⟨G,g,ask⟩⟩

end IU13B1.Decode
