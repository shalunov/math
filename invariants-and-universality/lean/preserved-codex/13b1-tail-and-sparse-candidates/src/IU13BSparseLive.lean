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

def Linked (M : ZFCModel.{0}) (F R a b : M.obj) :=
  ∃ p, M.mem p F ∧ (Row M R p a b ∨ Row M R p b a)

def Forward (M : ZFCModel.{0}) (F R a b : M.obj) :=
  ∀ x, Read.Live M F a x → ∃ y, Read.Live M F b y ∧ Linked M F R x y

def Break (M : ZFCModel.{0}) (F R a b : M.obj) :=
  ∃ x, Read.Live M F a x ∧ ∀ y, Read.Live M F b y → Linked M F R x y

theorem flip (l : Linked M F R a b) : Linked M F R b a := by
  obtain ⟨p,h,z⟩ := l
  exact ⟨p,h,z.symm⟩

theorem miss {pol : Bool} (l : Linked M F R a b)
    (k : ¬(if pol then interpret M F a = interpret M F b else interpret M F a ≠ interpret M F b)) :
    ∃ i j, Linked M F R i j ∧
      ¬(if pol then interpret M F i = interpret M F j else interpret M F i ≠ interpret M F j) ∧
      ∀ x y, Read.Live M F i x → Linked M F R x y →
        (if pol then interpret M F x = interpret M F y else interpret M F x ≠ interpret M F y) := by
  obtain ⟨D,t,d⟩ := ground_transitive_cover M R
  obtain ⟨_,g,v⟩ := Read.evaluate t F
  have val (x) (h : M.mem x D) : M.app g x = interpret M F x :=
    (interprets M F x).choose_spec _ _ _ v h
  have bounded (x y) (h : Linked M F R x y) : M.mem x D ∧ M.mem y D := by
    obtain ⟨_,_,z|z⟩ := h
    · exact (row_inside t d z).2
    exact (row_inside t d z).2.symm
  have code : M.D (fun s => ∃ y u v, Linked M (s 1) (s 2) (s 0) y ∧
      M.atPair (s 3) (s 0) u ∧ M.atPair (s 3) y v ∧ ¬(if pol then u = v else u ≠ v)) := by
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    apply ZFCModel.D.some
    apply ZFCModel.D.both
    · unfold Linked
      apply ZFCModel.D.some
      exact (ZFCModel.D.atom M 0 5).both ((BinaryNames.dRow M 6 0 4 3).either (BinaryNames.dRow M 6 0 3 4))
    apply ZFCModel.D.both (ZFCModel.D.atPair M 6 3 1)
    apply ZFCModel.D.both (ZFCModel.D.atPair M 6 2 0)
    cases pol
    · exact (ZFCModel.D.equal M 1 0).neg.neg
    exact (ZFCModel.D.equal M 1 0).neg
  obtain ⟨B,c⟩ := M.cut D (push F (push R (M.env g))) _ code
  have eq (x) : M.mem x B ↔ M.mem x D ∧
      ∃ y u v, Linked M F R x y ∧ M.atPair g x u ∧ M.atPair g y v ∧
        ¬(if pol then u = v else u ≠ v) := c x
  have add (x y) (h : Linked M F R x y)
      (u : ¬(if pol then interpret M F x = interpret M F y else interpret M F x ≠ interpret M F y)) :
      M.mem x B := by
    obtain ⟨i,j⟩ := bounded _ _ h
    rw [←val x i,←val y j] at u
    exact (eq _).mpr ⟨i,y,_,_,h,(v.map.2 _ i).2,(v.map.2 _ j).2,u⟩
  obtain ⟨i,u,min⟩ := raw_name_minimal t (B := B) (fun _ h => ((eq _).mp h).1) ⟨a,add _ _ l k⟩
  obtain ⟨ix,j,_,_,w,q,r,e⟩ := (eq _).mp u
  rw [←map_at v.map q,←map_at v.map r,val _ ix,val _ (bounded _ _ w).2] at e
  exact ⟨i,j,w,e,fun _ _ hx l => Classical.byContradiction fun no => min _ (add _ _ l no) (Read.falls hx)⟩

end IU13B1.Sparse
