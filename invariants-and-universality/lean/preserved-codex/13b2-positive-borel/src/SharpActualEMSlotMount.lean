import SharpActualEMSlotEdges

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H B Plus T F E' D' I' S' R' W' Y J P K : V.obj}

theorem sharp_actual_em_slot_into_hull
    (q : SharpEMRealized G U A O γ Z E D I S R W H B Plus T F E' D' I' S' R' W' Y J)
    (tr : V.isTrans U) {X : V.obj} (xu : V.mem X U) (d : emSlotDef V U H X) :
    V.mem X H := by
  obtain ⟨v,f,vh,read⟩ := d
  let r := push 0 (fun i => i+2)
  let a := sharpRename r f
  let p := Formula.all (emAnd (.imp (.mem 0 1) a) (.imp a (.mem 0 1)))
  let Iu := fun x => V.mem x U
  have eq (y : V.obj) (yu : V.mem y U) : sharpClassSat V.mem Iu (push y v) p ↔ y = X := by
    have test (z : V.obj) (zu : V.mem z U) :
        sharpClassSat V.mem Iu (push z (push y v)) a ↔ V.mem z X := by
      have names : push z (push y v) ∘ r = push z v := by
        funext i
        cases i <;> rfl
      unfold a
      rw [sharp_actual_em_rename_sat,names]
      exact (read _ zu).symm
    have rel (z : V.obj) (zu : V.mem z U) :
        sharpClassSat V.mem Iu (push z (push y v))
          (emAnd (.imp (.mem 0 1) a) (.imp a (.mem 0 1))) ↔
        (V.mem z y ↔ V.mem z X) := by
      classical
      simp only [emAnd,sharpClassSat,imp_false,not_imp,test z zu]
      exact ⟨fun h => ⟨h.1,fun zx => Classical.byContradiction fun k => h.2 ⟨zx,k⟩⟩,fun h => ⟨h.mp,fun k => k.2 (h.mpr k.1)⟩⟩
    constructor
    · intro h
      exact V.laws.ext _ _ fun z =>
        ⟨fun zy => let zu := tr _ yu _ zy
          ((rel z zu).mp (h _ zu)).mp zy,
          fun zx => let zu := tr _ xu _ zx
          ((rel z zu).mp (h _ zu)).mpr zx⟩
    · rintro rfl z zu
      exact (rel _ zu).mpr Iff.rfl
  exact sharp_actual_em_unique_into_hull q v vh p xu ((eq _ xu).mpr rfl) (fun y yu => (eq y yu).mp)

/-- Every source parameter is in the actual hull. The only special
parameter supplied by the mounting is A. -/
theorem sharp_actual_em_padded_slots_into_hull
    (q : SharpEMRealized G U A O γ Z E D I S R W H B Plus T F E' D' I' S' R' W' Y J)
    (tr : V.isTrans U) (uc : SharpEMMountClosure V U) (ah : V.mem A H)
    {v : Nat → V.obj} (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (v 0)) (g : SharpEMGrammarAt V A v K)
    (vu : ∀ n, V.mem (v n) U) : ∀ n, V.mem (v n) H := by
  have wu : V.mem V.omega U := g.omega ▸ vu 1
  obtain ⟨wh,zh,oh,_⟩ := sharp_actual_em_omega_hull q tr wu
  have cl := sharp_actual_em_hull_closure q tr wu uc
  have tag (n : Nat) := oh _ (emCompiler_sharp_tag_natural V n)
  have child := cl.sUnion _ (cl.pair _ _ (cl.pair _ _ (tag 5) (tag 6))
    (cl.pair _ _ (tag 7) (tag 7)))
  have tail := cl.pair _ _ (cl.pair _ _ (tag 5) (tag 6)) (cl.pair _ _ (tag 7) (tag 7))
  have masks := cl.sUnion _ (cl.sUnion _ (cl.pair _ _
    (cl.pair _ _ (cl.pair _ _ zh (cl.pair _ _ (tag 0) (tag 1)))
      (cl.pair _ _ (cl.pair _ _ (tag 2) (tag 3)) (cl.pair _ _ (tag 4) (tag 4))))
    (cl.pair _ _ tail tail)))
  have ch := sharp_actual_em_slot_into_hull q tr (vu 0)
    (sharp_actual_em_padded_stock_def tr q.hull.inside wh oh child masks p stock)
  have atom := sharp_actual_em_padded_atom_def (R := v 3) tr q.hull.inside wh oh ch 0 g.el
  intro n
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|n
  · exact ch
  · rw [g.omega]
    exact wh
  · rw [g.zero]
    exact zh
  · exact sharp_actual_em_slot_into_hull q tr (vu 3) atom
  · exact sharp_actual_em_slot_into_hull q tr (vu 4)
      (sharp_actual_em_padded_atom_def tr q.hull.inside wh oh ch 1 g.er)
  · exact sharp_actual_em_slot_into_hull q tr (vu 5)
      (sharp_actual_em_padded_atom_def tr q.hull.inside wh oh ch 2 g.ml)
  · exact sharp_actual_em_slot_into_hull q tr (vu 6)
      (sharp_actual_em_padded_atom_def tr q.hull.inside wh oh ch 3 g.mr)
  · exact sharp_actual_em_slot_into_hull q tr (vu 7)
      (sharp_actual_em_padded_atom_def tr q.hull.inside wh oh ch 4 g.mk)
  · rw [g.marked]
    exact ah
  · exact sharp_actual_em_slot_into_hull q tr (vu 9)
      (sharp_actual_em_padded_child_def tr q.hull.inside oh ch 5 g.fl)
  · exact sharp_actual_em_slot_into_hull q tr (vu 10)
      (sharp_actual_em_padded_child_def tr q.hull.inside oh ch 6 g.fr)
  · exact sharp_actual_em_slot_into_hull q tr (vu 11)
      (sharp_actual_em_padded_child_def tr q.hull.inside oh ch 7 g.body)
  · rw [g.tail]
    exact zh

theorem sharp_actual_em_padded_realized
    (q : SharpEMRealized G U A O γ Z E D I S R W H B Plus T F E' D' I' S' R' W' Y J)
    (tr : V.isTrans U) (uc : SharpEMMountClosure V U) (ah : V.mem A H)
    {v : Nat → V.obj} (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (v 0)) (g : SharpEMGrammarAt V A v K)
    (vu : ∀ n, V.mem (v n) U) :
    sharpEMMountedGrammar V A H F v ∧ ∀ n, V.app F (v n) = v n := by
  have wu : V.mem V.omega U := g.omega ▸ vu 1
  obtain ⟨_,_,oh,_⟩ := sharp_actual_em_omega_hull q tr wu
  have cl := sharp_actual_em_hull_closure q tr wu uc
  have vh := sharp_actual_em_padded_slots_into_hull q tr uc ah p stock g vu
  exact ⟨sharp_actual_em_mounted_padded cl oh q.trans q.map q.onto q.atomic q.mark p stock g vh,
    sharp_actual_em_padded_slots_fixed cl oh q.trans q.map q.onto q.atomic q.mark p stock g vh⟩

end IU13B2.Dyadic.InternalTree.Loom
