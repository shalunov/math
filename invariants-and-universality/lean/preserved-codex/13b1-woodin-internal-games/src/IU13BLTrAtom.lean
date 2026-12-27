import IU13BLTrEx

/-! Atomic equality and membership are tested using the original
complete row relation and order edges at the same tuple coordinates. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Extension
variable {M : ZFCModel.{0}} {X N j R S n W U i k A : M.obj} {b : Prop}

def GraphAtom (M : ZFCModel.{0}) (R S U i k A : M.obj) (b : Prop) :=
  ∀ p s, M.atPair R p p → M.mem s U →
    (M.atPair A p s ↔ ∃ x, M.atPair s i x ∧ ∃ y, M.atPair s k y ∧
      ((b ∧ M.atPair S p (M.ordered x y)) ∨ (¬b ∧ HasChild M R S p x y)))

theorem graph_atom (v : Tuples M n W U) (hi : M.mem i n) (hk : M.mem k n) :
    GraphAtom M R S U i k A b ↔ AtomTable M R S U i k A b := by
  unfold GraphAtom AtomTable
  apply forall_congr'
  intro p
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hs
  apply iff_congr Iff.rfl
  have m := v.1 _ hs
  constructor
  · rintro ⟨x,q,y,r,h⟩
    rwa [map_at m q,map_at m r]
  · exact fun h => ⟨_,(m.2 _ hi).2,_,(m.2 _ hk).2,h⟩

namespace Bounded

theorem child (M : ZFCModel.{0}) (r a p x y : Nat) :
    Bounded M (fun v => HasChild M (v r) (v a) (v p) (v x) (v y)) := by
  unfold HasChild
  apply guarded
  · apply both
    · unfold Reads
      apply valSome
      apply edge
    apply row
  · exact fun _ tx _ m _ h => Emb.BisimTest.name_mem tx (m y) h.1

theorem prop (M : ZFCModel.{0}) (b : Prop) : Bounded M (fun _ => b) := by
  by_cases h : b
  · exact (eq M 0 0).congr fun _ => ⟨fun _ => h,fun _ => rfl⟩
  · exact (eq M 0 0).neg.congr fun _ => ⟨fun n => (n rfl).elim,fun t => (h t).elim⟩

theorem atomTable (M : ZFCModel.{0}) (b : Prop) :
    Bounded M (fun v => GraphAtom M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) b) := by
  unfold GraphAtom
  apply table
  apply iff
  · apply edge
  apply valSome
  apply valSome
  apply either
  · apply both
    · apply prop
    apply row
  · apply both
    · apply prop
    apply child

end Bounded

theorem transfer_atom (e : Elementary M X N j) (tx : M.isTrans X) (tn : M.isTrans N)
    (mr : M.mem R X) (ms : M.mem S X) (mn : M.mem n X) (mw : M.mem W X)
    (mu : M.mem U X) (mi : M.mem i X) (mk : M.mem k X) (ma : M.mem A X)
    (v : Tuples M n W U) (hi : M.mem i n) (hk : M.mem k n)
    (h : AtomTable M R S U i k A b) :
    AtomTable M (M.app j R) (M.app j S) (M.app j U) (M.app j i) (M.app j k) (M.app j A) b :=
  (graph_atom (transfer_tuples e tx tn mn mw mu v)
    ((e.mem_iff mi mn).mpr hi) ((e.mem_iff mk mn).mpr hk)).mp
    (((Bounded.atomTable M b).transfer6 e tx tn mr ms mu mi mk ma).mp
      ((graph_atom v hi hk).mpr h))

end IU13B1.Large.Lift
