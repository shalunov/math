import IU13BBoundExists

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


theorem each (i : Nat) (h : Portable (fun M s => Φ M (fun k => s (k+1)) (s 0))) :
    Portable (fun M s => ∀ x, M.mem x (s i) → Φ M s x) := by
  obtain ⟨u,W,e⟩ := h
  let R := fun (M : ZFCModel.{0}) (E D p : M.obj) (s : Env M) =>
    ∀ q x, M.atPair E q p → IU11121.Extension.Reads M E q x (s i) →
      W M E D q (push x s)
  have d : OpenTest R := by
    intro V E D p r
    apply Up.all₂
    · apply Up.guard (edge V (E+2) 1 (p+2))
      apply Up.guard (reads V (E+2) 1 0 (r i+2))
      apply (e.1 V (E+2) (D+2) 1 (push 0 (fun i => r i+2))).congr
      intro s
      rw [compose_push]
      exact Iff.rfl
    intro _ t _ m _ _ n
    obtain ⟨z,k⟩ := not_imp.mp n
    exact ⟨(entry_inside t (m E) z).1,read_inside t (m (r i)) (not_imp.mp k).1⟩
  refine ⟨allF (toF (memF 0 (i+1)) u),R,d,?_,?_⟩
  · intro V _ O B p s a q x l z
    apply e.2.1 B q (push x s)
    intro G g m
    obtain ⟨t,y,k⟩ := z
    exact a g (g.weaker _ m _ ((B.edge _ _).mp l)) (g.name x)
      ((g.members _ _).mpr ⟨x,t,g.weaker _ m _ ((B.edge _ _).mp y),k,rfl⟩)
  intro V N ι I G C E D p s l v m a x h
  obtain ⟨u,⟨t,i₀,y⟩,rfl⟩ := (visible_members v _ _).mp h
  obtain ⟨q,k,z,r⟩ := l.dir _ m _ i₀
  exact e.2.2 (push u s) l v k (a q u z ⟨_,r,y⟩)

end IU13B1.Bound
