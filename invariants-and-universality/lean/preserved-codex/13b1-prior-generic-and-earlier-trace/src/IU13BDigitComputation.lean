import IU13BDigitProgram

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
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}

def Computes (M : ZFCModel.{0}) (π v t b : M.obj) :=
  real M t ∧ real M b ∧ ∀ i, M.mem i M.omega → (M.mem i b ↔ Scan M π v (SetOf M t) i)

theorem computes (z : Transport ι (Stream M d G) (SetOf N t'))
    (a : Lines M π v d G ι b') : Computes N (ι.j π) (ι.j v) t' b' := by
  refine ⟨(N.laws.power_spec _ _).mpr ?_,a.1,?_⟩
  · intro n h
    obtain ⟨i,k,rfl⟩ := (z.2 n).mp h
    exact (Reading.digit ι _).mpr ⟨i,k.1,rfl⟩
  intro n h
  obtain ⟨i,k,rfl⟩ := (Reading.digit ι _).mp h
  exact (a.2 _ k).trans (z.scan _).symm

theorem Computes.dependency (y : Computes M π v t b) (z : Computes M π v u c)
    (i₀ : Difference M b c) :
    ∃ i n, M.mem i M.omega ∧ M.mem n M.omega ∧ StemCode.Bit M π v i n ∧
      ¬(M.mem i b ↔ M.mem i c) ∧ ¬(M.mem n t ↔ M.mem n u) := by
  obtain ⟨i,h,k⟩ := i₀
  by_cases e : M.mem i b
  · obtain ⟨n,q,g⟩ := (y.2.2 i h).mp e
    refine ⟨i,n,h,(M.laws.power_spec _ _).mp y.1 _ q,g,k,?_⟩
    intro l
    exact k (iff_of_true e ((z.2.2 _ h).mpr ⟨n,l.mp q,g⟩))
  have a : M.mem i c := Classical.byContradiction fun b => k (iff_of_false e b)
  obtain ⟨n,q,g⟩ := (z.2.2 _ h).mp a
  exact ⟨i,n,h,(M.laws.power_spec _ _).mp z.1 _ q,g,k,
    fun l => e ((y.2.2 _ h).mpr ⟨n,l.mpr q,g⟩)⟩

theorem Computes.unique (y : Computes M π v t b) (z : Computes M π v t c) : b = c := by
  by_contra e
  obtain ⟨_,_,_,_,_,_,n⟩ := y.dependency z (differs y.2.1 z.2.1 e)
  exact n Iff.rfl

end IU13B1.Digit
