import IU13BStagesCompose

namespace IU13B1.PrefixFilter
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f i j k m n p q r s t u v w x y : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate


def Coherent (ι : Inclusion M N) (T C E d : M.obj) (Z : Set M.obj) :=
  ∀ a, M.mem a d → ∃ S R π, M.mem S T ∧ Restriction M C E a S R π ∧
    Induced M T S R (Motion.View M S Z) ∧
    (∃ J', Visible ι J' (Motion.View M S Z)) ∧
    Stretch.Image M R π Z (Motion.View M S Z) ∧
    (∀ p ∈ Z, M.app π p ∈ Motion.View M S Z) ∧
    ∀ b S₀ E₀ π₀, M.sub a b → Restriction M C E b S₀ E₀ π₀ →
      (∀ p, M.mem p C → M.app π (M.app π₀ p) = M.app π p) ∧
      Motion.View M S (Motion.View M S₀ Z) = Motion.View M S Z ∧
      Stretch.Image M R π (Motion.View M S₀ Z) (Motion.View M S Z)

def FragmentFor (M : ZFCModel.{0}) (T C E d : M.obj) (φ ψ θ : Formula) :=
  Candidate.Sat M T M.mem (push C (push E (M.env d))) φ ∧
    Satisfies M T (separation ψ) ∧ Satisfies M T (separation θ)

theorem stages (M : ZFCModel.{0}) :
    ∃ φ ψ ξ, (∀ s, φ.holds M.mem s ↔ Rules M (s 0) (s 1) (s 2)) ∧
    ∀ T C E d, M.isTrans T → M.mem C T → M.mem E T → M.mem d T → M.mem d M.omegaTwo →
      Ordered M C E → FragmentFor M T C E d φ ψ ξ →
      ∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z, Visible ι I Z →
        Induced M T C E Z → Coherent ι T C E d Z := by
  obtain ⟨φ,sem,u⟩ := decoded_rules M
  obtain ⟨ψ,v'⟩ := initial_separation M
  obtain ⟨ξ,w'⟩ := cut_separation M
  refine ⟨φ,ψ,ξ,sem,?_⟩
  rintro T C E d tr hc he hd hd' o ⟨truth,hψ,hξ⟩ N ι I Z vis ind a ha
  have law := u _ _ _ _ tr hc he hd (ord_mem M.laws.omegaTwo_spec.1.1 hd') o truth
  obtain ⟨S,hs,cs⟩ := v' _ tr hψ _ _ hc (tr _ hd _ ha)
  obtain ⟨R,π,h⟩ := restrict_at o law (M.laws.omegaTwo_spec.1.1.1 _ hd' _ ha) cs
  exact ⟨S,R,π,hs,h,induced h ind (w' _ tr hξ _ _ _ hc he hs),
    viewed vis _,trace_exact h ind,projected h ind,fun _ _ _ _ ab h₀ => nested h ind h₀ ab⟩

end IU13B1.PrefixFilter
