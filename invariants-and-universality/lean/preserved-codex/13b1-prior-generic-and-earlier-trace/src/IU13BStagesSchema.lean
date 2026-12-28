import IU13BStagesTruth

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


def separation (φ : Formula) : Formula :=
  ex (.all (iffF (.mem 0 1) (both (.mem 0 2) φ)))

def Satisfies (M : ZFCModel.{0}) (T : M.obj) (φ : Formula) :=
  ∀ s, Inside M T s → Candidate.Sat M T M.mem s φ

theorem separate (tr : M.isTrans T) (sep : Satisfies M T (separation θ))
    {Q : Certificate.Env M → Prop}
    (abs₀ : ∀ s, Inside M T s → (Candidate.Sat M T M.mem s θ ↔ Q s))
    {s : Certificate.Env M} (ins : Inside M T s) :
    ∃ Y, M.mem Y T ∧ ∀ y, M.mem y Y ↔ M.mem y (s 0) ∧ Q (push y (push Y s)) := by
  obtain ⟨Y,hy,mm⟩ := (sat_ex M T s _).mp (sep s ins)
  refine ⟨_,hy,?_⟩
  intro y
  by_cases yn : M.mem y T
  · let t := push y (push Y s)
    have h₀ : M.mem y Y ↔ Candidate.Sat M T M.mem t (both (.mem 0 2) θ) :=
      ⟨((sat_both M T t _ _).mp (mm y yn)).1,((sat_both M T t _ _).mp (mm y yn)).2⟩
    exact h₀.trans ((sat_both M T t _ _).trans
      (and_congr Iff.rfl (abs₀ t (Certificate.extend (Certificate.extend ins hy) yn))))
  exact ⟨fun h => (yn (tr _ hy _ h)).elim,fun h => (yn (tr _ (ins 0) _ h.1)).elim⟩

theorem abs_test (M : ZFCModel.{0}) (C E R π X p y : Nat) :
    Absolute M (fun s => ∃ q r, M.mem q (s C) ∧ M.atPair (s E) q (s p) ∧
      M.atPair (s π) q r ∧ M.atPair (s R) (s y) r ∧ Decision M (s E) (s R) (s π) (s X) q) := by
  apply Absolute.some
  · apply Absolute.some
    · exact (atom M 1 (C+2)).both ((edge M (E+2) 1 (p+2)).both
        ((edge M (π+2) 1 0).both ((edge M (R+2) (y+2) 0).both
          (abs_decision M (E+2) (R+2) (π+2) (X+2) 1))))
    exact fun _ tr _ i' _ w' => (entry_inside tr (i' (π+1)) w'.2.2.1).2
  exact fun _ tr _ i' _ w' => tr _ (i' C) _ w'.choose_spec.1

end IU13B1.PrefixFilter
