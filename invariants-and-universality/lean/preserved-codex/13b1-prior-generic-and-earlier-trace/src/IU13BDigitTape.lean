import IU13BDigitTable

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

def Binary (M : ZFCModel.{0}) (π v R : M.obj) :=
  ∀ i n, M.mem i M.omega → M.mem n M.omega →
    (M.atPair R i n ↔ StemCode.Bit M π v i n)

theorem binary (M : ZFCModel.{0}) (π v : M.obj) :
    ∃ w R, real M w ∧ Chart M w R ∧ Binary M π v R := by
  obtain ⟨R,h⟩ := M.relate M.omega M.omega (push π (M.env v))
    (fun s => StemCode.Bit M (s 2) (s 3) (s 0) (s 1))
    (by unfold StemCode.Bit StemCode.Address; int16410)
  obtain ⟨w,z,q⟩ := word M R
  exact ⟨w,R,z,q,h.2⟩

theorem Chart.transfer (a : Chart M w R) (b : Chart M w S) (h : Binary M π v R) :
    Binary M π v S :=
  fun _ _ i j => (coincide b a i j).trans (h _ _ i j)

theorem table_iff (h : Binary M π v R) :
    Table M M.omega C d R j ↔ Motion.Matrix M C d π v j := by
  constructor
  · rintro ⟨B,a,b,f,g⟩
    refine ⟨B,a,b,fun z p hp => ⟨?_,?_⟩⟩
    · intro k
      obtain ⟨i,n,hi,hn,m,l,y⟩ := f _ _ k hp
      exact ⟨i,n,hi,hn,m,(h _ _ hi hn).mp l,y⟩
    rintro ⟨i,n,hi,hn,m,l,y⟩
    exact g _ _ hi hn ((h _ _ hi hn).mpr l) _ _ m y hp
  rintro ⟨B,a,b,f⟩
  refine ⟨B,a,b,?_,?_⟩
  · intro z p k hp
    obtain ⟨i,n,hi,hn,m,l,y⟩ := (f z p hp).mp k
    exact ⟨i,n,hi,hn,m,(h _ _ hi hn).mpr l,y⟩
  intro i n hi hn l p z m y hp
  exact (f _ _ hp).mpr ⟨i,n,hi,hn,m,(h _ _ hi hn).mp l,y⟩

end IU13B1.Digit
