import IU13BSparseLive

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

theorem equal_values (w : ∀ i j, Linked M F R i j → Forward M F R i j)
    (l : Linked M F R a b) : interpret M F a = interpret M F b := by
  by_contra e
  obtain ⟨i,j,h,n,m⟩ := miss (pol := true) l e
  apply n
  apply M.laws.ext
  intro v
  rw [InternalTree.Rise.interpret_iff,InternalTree.Rise.interpret_iff]
  constructor
  · rintro ⟨x,u,rfl⟩
    obtain ⟨y,k,s⟩ := w _ _ h _ u
    exact ⟨y,k,Eq.symm (m x y u s)⟩
  rintro ⟨y,u,rfl⟩
  obtain ⟨x,k,s⟩ := w _ _ (flip h) _ u
  exact ⟨x,k,m x y k (flip s)⟩

theorem unequal_values
    (w : ∀ i j, Linked M F R i j → Break M F R i j ∨ Break M F R j i)
    (l : Linked M F R a b) : interpret M F a ≠ interpret M F b := by
  intro e
  obtain ⟨i,j,h,n,m⟩ := miss (pol := false) l (fun k => k e)
  have eq : interpret M F i = interpret M F j := Classical.byContradiction n
  rcases w _ _ h with ⟨x,k,r⟩|⟨y,k,r⟩
  · have z := (InternalTree.Rise.interpret_iff M F i _).mpr ⟨x,k,rfl⟩
    rw [eq] at z
    obtain ⟨y,u,v⟩ := (InternalTree.Rise.interpret_iff M F j _).mp z
    exact m x y k (r _ u) v.symm
  have z := (InternalTree.Rise.interpret_iff M F j _).mpr ⟨y,k,rfl⟩
  rw [←eq] at z
  obtain ⟨x,u,v⟩ := (InternalTree.Rise.interpret_iff M F i _).mp z
  exact m x y u (flip (r _ u)) v

end IU13B1.Sparse
