import IU13BDigitUniversal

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

def Diagonal (M : ZFCModel.{0}) (o S : M.obj) :=
  (∀ i, M.mem i o → M.atPair S i i) ∧
    ∀ i n, M.mem i o → M.mem n o → M.atPair S i n → i = n

theorem upDiagonal (M : ZFCModel.{0}) (o S : Nat) :
    Up M (fun s => Diagonal M (s o) (s S)) := by
  unfold Diagonal
  apply Up.both
  · apply Up.all
    · exact Up.guard (atom M 0 (o+1)) (edge M (S+1) 0 0).up
    exact fun _ tr _ m _ k => tr _ (m o) _ (not_imp.mp k).1
  apply Up.all₂
  · exact Up.guard (atom M 1 (o+2)) (Up.guard (atom M 0 (o+2))
      (Up.guard (edge M (S+2) 1 0) (equalUp M 1 0)))
  intro T tr s m i n k
  obtain ⟨a,k⟩ := not_imp.mp k
  exact ⟨tr _ (m o) _ a,tr _ (m o) _ (not_imp.mp k).1⟩

theorem diagonal (g : Grid M π) : ∃ h, ∀ i j, M.mem i M.omega → M.mem j M.omega →
    (StemCode.Bit M π h i j ↔ i = j) := by
  obtain ⟨h,l⟩ := M.cut M.omega (push π (M.env M.omega))
    (fun s => ∃ i, M.mem i (s 2) ∧ Address M (s 1) i i (s 0)) (by unfold Address; int16410)
  change ∀ x, M.mem x h ↔ M.mem x M.omega ∧ ∃ i, M.mem i M.omega ∧ Address M π i i x at l
  refine ⟨h,?_⟩
  intro i j hi _
  constructor
  · rintro ⟨x,hx,p⟩
    obtain ⟨_,_,_,q⟩ := (l x).mp hx
    obtain ⟨rfl,rfl⟩ := g.unique p q
    rfl
  rintro rfl
  obtain ⟨T,p,m,_⟩ := g
  obtain ⟨v,a⟩ := m.2 _ ((p _).mpr ⟨i,i,hi,hi,rfl⟩)
  exact ⟨_,(l _).mpr ⟨v,i,hi,address_iff.mpr a⟩,address_iff.mpr a⟩

theorem Diagonal.as_bits (s : Diagonal M M.omega S)
    (a : ∀ i j, M.mem i M.omega → M.mem j M.omega → (StemCode.Bit M π h i j ↔ i = j)) :
    Binary M π h S := by
  intro i n hi hn
  rw [a _ _ hi hn]
  exact ⟨s.2 _ _ hi hn,fun e => e ▸ s.1 _ hi⟩

end IU13B1.Digit
