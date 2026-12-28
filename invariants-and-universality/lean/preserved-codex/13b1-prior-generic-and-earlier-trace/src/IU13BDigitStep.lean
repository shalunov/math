import IU13BRankClockActual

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

def Step (M : ZFCModel.{0}) (z i j q : M.obj) :=
  (M.mem i j ∧ q = M.ordered j i) ∨
  (M.mem j i ∧ ∃ k, k = M.succ j ∧ q = M.ordered k i) ∨
  (i = j ∧ ∃ k, k = M.succ i ∧ q = M.ordered z k)

def Spin (M : ZFCModel.{0}) (z u : M.obj) :=
  (∃ p, p = M.ordered z z ∧ M.atPair u z p) ∧
  ∀ n p, M.atPair u n p → ∃ i j m q, p = M.ordered i j ∧ m = M.succ n ∧
    Step M z i j q ∧ M.atPair u m q

theorem spin (M : ZFCModel.{0}) :
    ∃ u, Spin M M.empty u ∧ ∀ n p q, M.atPair u n p → M.atPair u n q → p = q := by
  obtain ⟨A,h⟩ := M.cartesian M.omega M.omega
  obtain ⟨_,rel⟩ := M.relate A A (M.env M.empty)
    (fun s => ∃ i j, s 0 = M.ordered i j ∧ Step M (s 2) i j (s 1))
    (by unfold Step; sets16410)
  change M.Rel A A _ (fun p q => ∃ i j, p = M.ordered i j ∧ Step M M.empty i j q) at rel
  have z := M.laws.infinity.1.1
  obtain ⟨f,m,e⟩ := select rel (by
    intro p hp
    obtain ⟨i,j,hi,hj,rfl⟩ := (h _).mp hp
    rcases M.omega_ord.2.2 _ _ hi hj with rfl|y|y
    · exact ⟨_,(h _).mpr ⟨_,_,z,M.laws.infinity.1.2 _ hi,rfl⟩,_,_,rfl,.inr (.inr ⟨rfl,_,rfl,rfl⟩)⟩
    · exact ⟨_,(h _).mpr ⟨_,_,hj,hi,rfl⟩,_,_,rfl,.inl ⟨y,rfl⟩⟩
    exact ⟨_,(h _).mpr ⟨_,_,M.laws.infinity.1.2 _ hj,hi,rfl⟩,_,_,rfl,.inr (.inl ⟨y,_,rfl,rfl⟩)⟩)
  obtain ⟨u,t,r⟩ := M.iterate m ((h _).mpr ⟨_,_,z,z,rfl⟩)
  refine ⟨u,⟨⟨_,rfl,r.1⟩,?_⟩,fun _ _ _ a b => (map_at t a).symm.trans (map_at t b)⟩
  intro n p k
  have hp := (pair_domain t k).2
  obtain ⟨i,j,b,c⟩ := e _ hp
  exact ⟨i,j,_,_,b,rfl,c,r.2 _ _ _ _ k (m.2 _ hp).2 rfl⟩

end IU13B1.Digit
