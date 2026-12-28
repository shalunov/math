import IU13BSparseInternal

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

open InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

theorem gives (t : M.isTrans T) (i : M.mem x T) (F : M.obj) :
    Read.Gives M T F x (interpret M F x) := by
  obtain ⟨R,g,a⟩ := Read.evaluate t F
  refine ⟨g,?_,?_⟩
  · intro v w m p
    rw [← map_at a.map p]
    refine ⟨fun z h => ⟨_,(a.map.2 _ (Read.stays t m h)).2⟩,?_⟩
    intro u
    rw [a.rule v m]
    exact exists_congr fun z => and_congr_right fun h =>
      ⟨fun e => e ▸ (a.map.2 _ (Read.stays t m h)).2, map_at a.map⟩
  rw [interpret,← (interprets M F x).choose_spec T R g a i]
  exact (a.map.2 _ i).2

theorem code_value :
    Uniform (fun V s => s 0 = interpret V (s 1) (s 2)) := by
  have l : Uniform (fun V s => ∃ T, V.isTrans T ∧ V.mem (s 2) T ∧
      Read.Gives V T (s 1) (s 2) (s 0)) := by
    unfold Sets.isTrans Sets.sub Read.Gives Read.Run Read.Live
    packetFO
  obtain ⟨φ,c⟩ := l
  refine ⟨φ,fun M s => (c M s).trans ?_⟩
  constructor
  · rintro ⟨T,t,i,w⟩
    exact Read.same t i w (gives t i _)
  intro h
  obtain ⟨T,t,i⟩ := ground_transitive_cover M (s 2)
  exact ⟨T,t,i,h.symm ▸ gives t i _⟩

end IU13B1.Sparse
