import IU13BSparseChain
import IU13BSparseSchedule

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open InternalTree.Reading

theorem build (o : Ordered M C E) (h : M.Equinum M.omega T) (p₀ : M.mem t C) :
    ∃ F, M.mem t F ∧ Induced M T C E (SetOf M F) := by
  obtain ⟨w,u,_,v⟩ := h
  obtain ⟨f,m,b,s⟩ := sequence o u p₀
  obtain ⟨F,k,a,c,d⟩ := chain o m (fun n i => (s n i).1)
  have inF (i) (h : M.mem i M.omega) := (k (M.app f i)).mpr ⟨i,h,o.1 _ (m.2 _ h).1⟩
  refine ⟨F,b ▸ inF _ M.laws.infinity.1.1,a,c,d,?_⟩
  intro X x
  obtain ⟨i,l,rfl⟩ := v _ x
  rcases (s _ l).2 with z|z
  · exact ⟨_,inF _ (M.laws.infinity.1.2 _ l),.inl z⟩
  exact ⟨_,inF _ l,.inr z⟩

def unit (M : ZFCModel.{0}) : Inclusion M M where
  j := id
  inj := fun _ _ h => h
  members := fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩

variable {yes : Bool} {θ : Formula}

theorem Decoded.internal (h : Decoded M yes θ w x y T C E r K f U b t) :
    ∃ F, M.mem t F ∧ Induced M T C E (SetOf M F) ∧
      Evaluated (unit M) F yes r K f U b x y := by
  obtain ⟨_,z,_,_,_,_,_,_,_,_,_,_,_,_,_,o,_,_,e⟩ := id h
  obtain ⟨_,_,_,_,_,_,_,s,_⟩ := e
  obtain ⟨F,m,l⟩ := build o z s
  have v : Visible (unit M) F (SetOf M F) :=
    fun _ => ⟨fun i => ⟨_,i,rfl⟩,fun ⟨_,i,k⟩ => k ▸ i⟩
  exact ⟨F,m,l,h.value l v m⟩

theorem Decoded.lifted (h : Decoded M yes θ w x y T C E r K f U b t)
    (ι : Inclusion M N) :
    ∃ F, M.mem t F ∧ Induced M T C E (SetOf M F) ∧
      Evaluated ι (ι.j F) yes r K f U b x y := by
  obtain ⟨F,m,l,_⟩ := h.internal
  have v : Visible ι (ι.j F) (SetOf M F) := ι.members F
  exact ⟨F,m,l,h.value l v m⟩

end IU13B1.Sparse
