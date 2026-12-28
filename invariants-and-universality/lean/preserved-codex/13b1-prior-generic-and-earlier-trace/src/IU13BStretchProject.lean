import IU13BViewsActual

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


structure Projection (M : ZFCModel.{0}) (C E S R π : M.obj) : Prop where
  above : Ordered M C E
  below : Ordered M S R
  map : M.Map π C S
  mono : ∀ p q, M.atPair E p q → M.atPair R (M.app π p) (M.app π q)
  extend : ∀ p, M.mem p C → ∀ s, M.atPair R s (M.app π p) →
    ∃ q, M.atPair E q p ∧ M.atPair R (M.app π q) s

def Decision (M : ZFCModel.{0}) (E R π X p : M.obj) :=
  (M.mem p X ∨ ∀ q, M.atPair E q p → ¬M.mem q X) ∧
  ∃ r, M.atPair π p r ∧ (M.atPair R r X ∨
    ∀ s, M.atPair R s r → ¬M.atPair R s X)

theorem dDecision (M : ZFCModel.{0}) (E R π X p : Nat) :
    M.D (fun s => Decision M (s E) (s R) (s π) (s X) (s p)) := by
  unfold Decision
  int16410

variable (v₀ : Projection M C E S R π)
include v₀ in
theorem Projection.dense (hp : M.mem p C) (X : M.obj) :
    ∃ q, M.atPair E q p ∧ Decision M E R π X q := by
  have inter : ∃ r, M.atPair E r p ∧ (M.atPair R (M.app π r) X ∨
      ∀ s, M.atPair R s (M.app π r) → ¬M.atPair R s X) := by
    by_cases l : ∃ s, M.atPair R s (M.app π p) ∧ M.atPair R s X
    · obtain ⟨s,i,j⟩ := l
      obtain ⟨r,a,b⟩ := v₀.extend p hp s i
      exact ⟨r,a,.inl (v₀.below.2.2 _ _ _ b j)⟩
    exact ⟨p,v₀.above.1 _ hp,.inr (fun _ i j => l ⟨_,i,j⟩)⟩
  obtain ⟨r,er,alt⟩ := inter
  have rest : ∃ q, M.atPair E q r ∧ (M.mem q X ∨ ∀ y, M.atPair E y q → ¬M.mem y X) := by
    by_cases l : ∃ q, M.atPair E q r ∧ M.mem q X
    · obtain ⟨q,a,b⟩ := l
      exact ⟨q,a,.inl b⟩
    exact ⟨r,v₀.above.1 _ (v₀.above.2.1 _ _ er).1,.inr (fun _ i j => l ⟨_,i,j⟩)⟩
  obtain ⟨q,eq,d₀⟩ := rest
  have a := v₀.mono _ _ eq
  exact ⟨q,v₀.above.2.2 _ _ _ eq er,d₀,_,(v₀.map.2 _ (v₀.above.2.1 _ _ eq).1).2,
    alt.imp (v₀.below.2.2 _ _ _ a) (fun k _ u => k _ (v₀.below.2.2 _ _ _ u a))⟩

end IU13B1.Stretch
