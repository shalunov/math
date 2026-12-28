import IU13BGuardScript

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

theorem original [Countable M.obj] (L : Presentation P)
    (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (z : TraceName.Resolved L A l π τ d r v X Y p q t K b) :
    ∃ w, real M w ∧ Code M π v X Y d r w ∧
      Script M L.carrier L.edges (M.power L.carrier) b t K w ∧ Standards L π v b t := by
  obtain ⟨_,_,_,scan⟩ := z.2.2
  obtain ⟨w,hw,co⟩ := code M π v Y r s.masks.sets.1 s.read.tags
  refine ⟨w,hw,co,?_,?_⟩
  · obtain ⟨u,S,R,a',⟨B,c,y⟩,s₁,s₂⟩ := co
    obtain ⟨J,rj⟩ := M.relate M.omega M.omega (M.env M.empty)
      (fun e => e 0 = e 1) (by int16410)
    change M.Rel _ _ J (fun x y => x = y) at rj
    have ds : Diagonal M M.omega J := ⟨fun _ i => (rj.2 _ _ i i).mpr rfl,
      fun _ _ i j => (rj.2 _ _ i j).mp⟩
    obtain ⟨k,k'⟩ := Digit.diagonal s.read.grid
    have ticks : Ticks M M.omega := ⟨M.pred,⟨_,rfl,M.laws.infinity.1.1⟩,fun _ e =>
      ⟨_,rfl,M.laws.infinity.1.2 _ e⟩⟩
    refine ⟨_,A,l,u,X,S,d,R,B,J,ticks,s.read.domain,a',c,ds,
      page L s.read.domain (fun g => (scan g).2.2) y,
      page L s.read.domain (fun g => (lines_iff k').mpr (scan g).1) (ds.as_bits k'),
      permit L s.read.domain s₁ s₂ s.read.tags ?_⟩
    intro G g h
    have u₀ := (((scan g).2.1 _).mp h).2.2
    exact ((scan g).1.pass).mp u₀
  intro G g
  exact computes (N := extension L g) (ι := checkInclusion L g) (t' := g.name t)
    (d := l) (π := π) (v := v) (b' := g.name b) (scan g).1 (scan g).2.2

end IU13B1.Guard
