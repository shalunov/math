import LoomTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open BinaryNames (Below)
open Fragment

/-- Finite instances of Separation. The only unbounded search in the
row construction ranges over certificates belonging to U itself. -/
def MatrixCut (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ P Q T N, V.mem P U → V.mem Q U → V.mem T U → V.mem N U →
    ∃ M, V.mem M U ∧ V.Rel Q P M (fun x p => Vote V P T p x N)

def FragmentOps (V : ZFCModel.{0}) (U : V.obj) :=
  PathOps V U ∧ cutAbove V U ∧ SeparatesRows V U ∧ Questions V U ∧ MatrixCut V U

theorem regular_fragment (h : Universe V k d H) (m : V.mem V.omega H) : FragmentOps V H := by
  refine ⟨regular_paths h m,cut_above h,separates_rows h,questions h,?_⟩
  intro P Q T N p q _ _
  obtain ⟨_,t⟩ := V.cartesian Q P
  obtain ⟨_,r⟩ := V.relate Q P (push P (push T (V.env N)))
    (fun s => Vote V (s 2) (s 3) (s 1) (s 0) (s 4)) (by unfold Vote; loomFO)
  exact ⟨_,h.subset (InternalTree.small_product h q p t) (fun _ i => (t _).mpr (r.1 _ i)),r⟩

theorem board (o : FragmentOps V U) (p : V.mem P U) (q : V.mem Q U) (n : V.mem N U) :
    ∃ D R T, Board V U P D R T ∧ V.mem Q D ∧ V.mem N D := by
  obtain ⟨D,d,t,i,j⟩ := o.2.1 _ _ q n
  obtain ⟨R,h,l⟩ := room_for o.1.toOperations p d
  obtain ⟨T,b,z⟩ := o.2.2.1 _ _ p h
  exact ⟨_,_,_,⟨o.1.toBasis,p,d,t,h,l,b,z,o.2.2.2.1⟩,i,j⟩

theorem name_table (o : FragmentOps V U) (p : V.mem P U) (q : V.mem Q U) (n : V.mem N U) :
    ∃ M, V.mem M U ∧
      ∀ F R v, FilterOver V U P F → Read.Evaluation V U F R v →
        ∀ x, V.mem x Q → (V.mem x (V.app v N) ↔ ∃ t, V.mem t F ∧ V.atPair M x t) := by
  obtain ⟨D,R,T,b,i,j⟩ := board o p q n
  have b₀ := b
  obtain ⟨_,_,_,t,h,r,m,l,_⟩ := b
  obtain ⟨M,k,w⟩ := o.2.2.2.2 _ _ _ _ p q m n
  refine ⟨M,k,?_⟩
  intro F Y v g e x a
  have eq (u) (z : Read.Live V F N u) :=
    local_truth b₀ g e (t _ i _ a) (Read.stays t j z)
  have gt : Selected V P F T x N ↔ ∃ s, V.mem s F ∧ V.atPair M x s :=
    exists_congr fun _ => and_congr_right fun d => (w.2 _ _ a (g.sub _ d)).symm
  rw [e.rule _ n,←gt,selected_iff o.1.toBasis l h m r g]
  exact exists_congr fun _ => and_congr_right fun c => eq_comm.trans (eq _ c).symm

theorem translate_name (o : FragmentOps V U) (p : V.mem P U) (q : V.mem Q U) (n : V.mem N U) :
    ∃ M, V.mem M U ∧ ∀ F R v, FilterOver V U P F → Read.Evaluation V U F R v →
      V.sub (V.app v N) Q → ReadsTable V Q M F (V.app v N) := by
  obtain ⟨M,k,w⟩ := name_table o p q n
  exact ⟨M,k,fun _ _ _ g e a x =>
    ⟨fun t => ⟨a _ t,(w _ _ _ g e _ (a _ t)).mp t⟩,fun t => (w _ _ _ g e _ t.1).mpr t.2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
