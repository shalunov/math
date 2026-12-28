import IU13BSparseLift
import IU13BTailActual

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

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

open FirstTrace

def ByExtension (M : ZFCModel.{0}) (C E : M.obj) :=
  ∀ p q, M.atPair E p q ↔ M.mem p C ∧ M.mem q C ∧ M.sub q p

theorem roster_filter (e : ByExtension M C E) (a : M.mem t F)
    (h : Induced M T C E (SetOf M F)) : FilterOver M T C F := by
  refine ⟨h.valid,⟨_,a⟩,?_,?_,?_⟩
  · exact fun p q i j k => h.up p i q ((e p q).mpr ⟨h.valid _ i,j,k⟩)
  · intro p q i j
    obtain ⟨s,l,u,v⟩ := h.dir p i q j
    exact ⟨s,l,((e _ _).mp u).2.2,((e _ _).mp v).2.2⟩
  intro D i z
  obtain ⟨p,a₀,b₀|b₀⟩ := h.resolves D i
  · exact ⟨_,a₀,b₀⟩
  obtain ⟨q,j,k⟩ := z.2 p (h.valid _ a₀)
  exact (b₀ q ((e _ _).mpr ⟨z.1 _ j,h.valid _ a₀,k⟩) j).elim

theorem Decoded.master (h : Decoded M yes θ w x y T C E r K f U b t)
    (z : Roster M T X C) (e : ByExtension M C E) :
    ∃ H v, FirstMaster M T X C t H v (M.sUnion H) ∧
      Induced M T C E (SetOf M H) ∧ Evaluated (unit M) H yes r K f U b x y := by
  obtain ⟨H,i,l,j⟩ := h.internal
  obtain ⟨v,k⟩ := chosen_coded_master z (sym_bound h.2.1) (roster_filter e i l) i
  exact ⟨_,_,k,l,j⟩

end IU13B1.Sparse
