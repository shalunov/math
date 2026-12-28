import IU13BStretchFibres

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


def Agenda (M : ZFCModel.{0}) (T C E S R π w : M.obj) :=
  M.Map w M.omega (M.power C) ∧ M.sub S T ∧
  (∀ i, M.mem i M.omega → ∃ X, M.mem X T ∧
    ∀ p, M.mem p (M.app w i) ↔ M.mem p C ∧ Decision M E R π X p) ∧
  (∀ X, M.mem X T → ∃ i, M.mem i M.omega ∧
    ∀ p, M.mem p (M.app w i) ↔ M.mem p C ∧ Decision M E R π X p)

theorem agenda (enum : M.Equinum M.omega T) (s' : M.sub S T) (C E R π : M.obj) :
    ∃ w, Agenda M T C E S R π w := by
  obtain ⟨b',mb,_,onto⟩ := enum
  obtain ⟨_,r'⟩ := M.relate M.omega (M.power C)
    (push b' (push C (push E (push R (M.env π)))))
    (fun s => ∃ X, M.atPair (s 2) (s 0) X ∧
      ∀ p, M.mem p (s 1) ↔ M.mem p (s 3) ∧ Decision M (s 4) (s 5) (s 6) X p)
    (by unfold Decision; int16410)
  change M.Rel _ _ _ (fun i Z => ∃ X, M.atPair b' i X ∧
    ∀ p, M.mem p Z ↔ M.mem p C ∧ Decision M E R π X p) at r'
  obtain ⟨w,mw,k'⟩ := select r' (by
    intro i hi
    obtain ⟨Z,j⟩ := M.cut C (push E (push R (push π (M.env (M.app b' i)))))
      (fun z => Decision M (z 1) (z 2) (z 3) (z 4) (z 0)) (by apply dDecision)
    exact ⟨Z,(M.laws.power_spec _ _).mpr (fun _ a => ((j _).mp a).1),_,(mb.2 _ hi).2,j⟩)
  have data (i) (hi : M.mem i M.omega) :
      ∀ p, M.mem p (M.app w i) ↔ M.mem p C ∧ Decision M E R π (M.app b' i) p := by
    obtain ⟨_,eq,t'⟩ := k' _ hi
    rw [map_at mb eq]
    exact t'
  refine ⟨_,mw,s',fun _ hi => ⟨_,(mb.2 _ hi).1,data _ hi⟩,?_⟩
  intro X hx
  obtain ⟨i,hi,rfl⟩ := onto _ hx
  exact ⟨i,hi,data _ hi⟩

theorem transfer_schedule (ι : Inclusion M N) (k' : Agenda M T C E S R π w) :
    N.Map (ι.j w) N.omega (ι.j (M.power C)) ∧
    ∀ i, M.mem i M.omega → ∀ p, N.mem (ι.j p) (N.app (ι.j w) (ι.j i)) ↔ M.mem p (M.app w i) := by
  have j' := map_image ι k'.1
  rw [ι.natural] at j'
  refine ⟨j',?_⟩
  intro i hi p
  rw [app_image ι k'.1 hi,ι.mem]

end IU13B1.Stretch
