import IU13BDigitStep

namespace IU13B1.Digit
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

def Place (M : ZFCModel.{0}) (u i j n : M.obj) :=
  ∃ p, p = M.ordered i j ∧ M.atPair u n p

theorem advance (h : Spin M M.empty u) (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (a : Place M u i j n) (b : Step M M.empty i j (M.ordered s t)) :
    Place M u s t (M.succ n) := by
  obtain ⟨_,rfl,d⟩ := a
  obtain ⟨i',j',_,q,e,rfl,k,w⟩ := h.2 _ _ d
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  have no (i j) (hj : M.mem j M.omega) (a : M.mem i j) (b : M.mem j i) : False :=
    not_self M j (M.omega_ord.2.1 _ hj _ a _ b)
  refine ⟨q,?_,w⟩
  rcases k with ⟨x,rfl⟩|⟨x,_,rfl,rfl⟩|⟨rfl,_,rfl,rfl⟩ <;>
    rcases b with ⟨y,e⟩|⟨y,_,rfl,e⟩|⟨y,_,rfl,e⟩
  · exact e.symm
  · exact (no _ _ hj x y).elim
  · exact (not_self M _ (y ▸ x)).elim
  · exact (no _ _ hi x y).elim
  · exact e.symm
  · exact (not_self M _ (y ▸ x)).elim
  · exact (not_self M _ y).elim
  · exact (not_self M _ y).elim
  exact e.symm

def Both (M : ZFCModel.{0}) (u v i j : M.obj) :=
  ∃ n, M.mem n M.omega ∧ Place M u i j n ∧ Place M v i j n

theorem move (h : Spin M M.empty u) (l : Spin M M.empty v)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (a : Both M u v i j) (b : Step M M.empty i j (M.ordered s t)) : Both M u v s t := by
  obtain ⟨n,hn,w,z⟩ := a
  exact ⟨_,M.laws.infinity.1.2 _ hn,advance h hi hj w b,advance l hi hj z b⟩

end IU13B1.Digit
