import IU13BBoundEither

namespace IU13B1.Bound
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

open InternalTree.SyntaxAll
variable {α β : Property} {W₁ W₂ : (M : ZFCModel.{0}) → M.obj → M.obj → M.obj → Env M → Prop} {env : Env M}
variable {Φ : (N : ZFCModel.{0}) → Env N → N.obj → Prop}


theorem compose_push {U V : Type} (f : U → V) (u : U) (s : Nat → U) :
    f ∘ push u s = push (f u) (f ∘ s) := by
  funext i
  cases i <;> rfl

theorem some (h : Portable (fun M s => Φ M (fun i => s (i+1)) (s 0))) :
    Portable (fun M s => ∃ x, Φ M s x) := by
  obtain ⟨u,W,e⟩ := h
  let R := fun M E D p s => ∃ x, W M E D p (push x s)
  have d : OpenTest R := by
    intro V E D p r
    apply Up.some
    have t := e.1 V (E+1) (D+1) (p+1) (push 0 (fun i => r i+1))
    apply t.congr
    intro s
    rw [compose_push]
    exact Iff.rfl
  refine ⟨exF u,Densely R,upDense d,?_,?_⟩
  · intro V _ O B p s a
    apply dense B d
    intro G g m q i
    obtain ⟨x,f⟩ := a g m
    obtain ⟨z,rfl⟩ := as_name g x
    obtain ⟨r,k,j⟩ := refine_to B u e (env := push z s) g i f
    exact ⟨_,k,_,j⟩
  intro V N ι I G C E D p s l v m a
  obtain ⟨r,j,x,t⟩ := l.hit m a
  exact ⟨_,e.2.2 _ l v j t⟩

end IU13B1.Bound
