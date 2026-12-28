import IU13BStretchProject

namespace IU13B1.Stretch
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}


variable (v₀ : Projection M C E S R π)

def Query (M : ZFCModel.{0}) (C E S R π X p y : M.obj) :=
  M.mem y S ∧ ∃ q r, M.mem q C ∧ M.atPair E q p ∧ M.atPair π q r ∧
    M.atPair R y r ∧ Decision M E R π X q

def Closed (M : ZFCModel.{0}) (T C E S R π : M.obj) :=
  ∀ X p, M.mem X T → M.mem p C →
    ∃ Y, M.mem Y T ∧ ∀ y, M.mem y Y ↔ Query M C E S R π X p y

theorem dQuery (M : ZFCModel.{0}) (C E S R π X p y : Nat) :
    M.D (fun s => Query M (s C) (s E) (s S) (s R) (s π) (s X) (s p) (s y)) := by
  unfold Query Decision
  int16410

include v₀ in
theorem Projection.pick (cp : Closed M T C E S R π) (g : Induced M T S R G)
    (hp : M.mem p C) (ap : M.app π p ∈ G) (hx : M.mem X T) :
    ∃ q, M.atPair E q p ∧ M.app π q ∈ G ∧ Decision M E R π X q := by
  obtain ⟨Y,j',cond⟩ := cp _ p hx hp
  obtain ⟨y,hy,hit|miss⟩ := g.resolves _ j'
  · obtain ⟨_,q,r,_,eq,u',a',d'⟩ := (cond _).mp hit
    exact ⟨q,eq,(map_at v₀.map u').symm ▸ g.up _ hy _ a',d'⟩
  obtain ⟨s,_,e₁,e₂⟩ := g.dir _ hy _ ap
  obtain ⟨r,u',v'⟩ := v₀.extend _ hp _ e₂
  obtain ⟨q,t',d'⟩ := v₀.dense (v₀.above.2.1 _ _ u').1 X
  have q₀ := (v₀.above.2.1 _ _ t').1
  have z := v₀.map.2 _ q₀
  have k' := v₀.below.2.2 _ _ _ (v₀.below.2.2 _ _ _ (v₀.mono _ _ t') v') e₁
  exact (miss _ k' ((cond _).mpr
    ⟨z.1,q,_,q₀,v₀.above.2.2 _ _ _ t' u',z.2,v₀.below.1 _ z.1,d'⟩)).elim

end IU13B1.Stretch
