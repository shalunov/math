import IU13BSparseRoster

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

/-- Every supported row of the candidate graph already occurs in the
supporting assignment, with the canonical check label for that row. -/
def Assignment (M : ZFCModel.{0}) (C f : M.obj) :=
  ∀ p v, M.mem p C → M.atPair f v p → ∃ l, M.mem l p ∧ Checked M C l v

theorem Decoded.entry (h : Decoded M yes θ w x y T C E r K f U b t)
    (a : Assignment M C f) (l : Induced M T C E (SetOf M F)) (i : M.mem t F) :
    M.atPair (M.sUnion F) x y := by
  have j : Visible (unit M) F (SetOf M F) :=
    fun _ => ⟨fun v => ⟨_,v,rfl⟩,fun ⟨_,v,k⟩ => k ▸ v⟩
  obtain ⟨_,u,_⟩ := h.value l j i
  change M.mem (M.ordered x y) (interpret M F f) at u
  obtain ⟨v,⟨p,k,e⟩,w⟩ := (interpret_iff M F f _).mp u
  obtain ⟨z,m,d⟩ := a p v (l.valid _ k) e
  have q : z = M.ordered x y := (label j i (l.valid t i) d).symm.trans w
  exact (M.laws.union_spec _ _).mpr ⟨p,k,q ▸ m⟩

theorem assignment (M : ZFCModel.{0}) (C : M.obj) :
    ∃ f, Assignment M C f ∧ ∀ p, M.mem p C → ∀ l, M.mem l p →
      ∃ v, Checked M C l v ∧ M.atPair f v p := by
  obtain ⟨T,g,h⟩ := family (x := M.sUnion C) (fun i _ => labels_total M C i)
  obtain ⟨f,b⟩ := M.relate (M.sUnion (M.sUnion T)) C (M.env T)
    (fun s => ∃ l, M.mem l (s 1) ∧ M.atPair (s 2) l (s 0)) (by int16410)
  refine ⟨f,?_,?_⟩
  · intro p v i e
    obtain ⟨_,_,k,_,j⟩ := b.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) j
    obtain ⟨l,m,u⟩ := (b.2 _ _ k i).mp e
    exact ⟨l,m,T,g,u⟩
  intro p i l m
  obtain ⟨v,u⟩ := h l ((M.laws.union_spec _ _).mpr ⟨p,i,m⟩)
  exact ⟨_,⟨T,g,u⟩,(b.2 _ _ (second_bound u) i).mpr ⟨_,m,u⟩⟩

end IU13B1.Sparse
