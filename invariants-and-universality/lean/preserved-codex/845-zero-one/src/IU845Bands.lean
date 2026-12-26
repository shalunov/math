import IU845Weight
import ICUpper
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000
variable {h : ZF z w}

def grid845 (z w k d u : V) := cut z w u ∧
  ∀ a b, rat z w a b → (G u a b ↔ ratioLt w a b k d)

namespace NN
def stepCut (i k : NN h) : Mass h := Mass.real (Q.grid i.unitFee.pos k)

theorem stepCode (i k : NN h) : grid845 z w k.val i.next.val x ↔ x = (stepCut i k).val := by
  have eq (a b : V) (ab : rat z w a b) :
      G (stepCut i k).val a b ↔ ratioLt w a b k.val i.next.val :=
    (Mass.rational (Q.ofRat h ab) (Q.grid i.unitFee.pos k)).trans
      (NN.ratio (i := (Q.ofRat h ab).n) (j := (Q.ofRat h ab).d)
        (k := k) (l := i.next)).symm
  exact ⟨fun e => h.cutExt e.1 (stepCut i k).ok fun a b ab =>
    (e.2 a b ab).trans (eq _ _ ab).symm,by rintro rfl; exact ⟨(stepCut i k).ok,eq⟩⟩

theorem stepDiff (i k : NN h) : i.stepCut k.next ≤ i.stepCut k + i.fee := by
  by_contra no
  obtain ⟨a,b,p,q,na,nb,ap,bq,v⟩ := h.upperOffers (i.stepCut k).ok i.fee.ok
    (i.stepCut k.next).ok (Mass.sum _ _) no
  have ka : Q.grid i.unitFee.pos k ≤ a := by
    rcases Q.compareOr a (Q.grid i.unitFee.pos k) with l|l
    · exact (na ((Mass.rational _ _).mpr l)).elim
    exact l
  have qb : Q.grid i.unitFee.pos 1 ≤ b := by
    rcases Q.compareOr b (Q.grid i.unitFee.pos 1) with l|l
    · exact (nb ((Mass.rational _ _).mpr l)).elim
    exact l
  have l := (Mass.rational _ (Q.grid i.unitFee.pos k.next)).mp v
  rw [← NN.addOne] at l
  exact l.not_ge ((Q.gridAdd i.unitFee.pos k 1).1.trans
    (Q.plusLe (ka.trans ap.le) (qb.trans bq.le)))

theorem stepEnd (i : NN h) : (1 : Mass h) ≤ i.stepCut i.next := by
  refine le_trans (b := Mass.real (1 : Q h)) ?_ (Mass.realLe ?_)
  · apply h.compareCuts Mass.isOne.1 (Mass.real 1).ok
    intro p a
    exact (Mass.rational _ _).mpr ((Q.ltOne p).mpr (Mass.isOne.2 _ _ p.ratOf |>.mp a))
  · change 1 * i.next ≤ i.next * 1
    simp only [one_mul,mul_one,le_refl]
end NN

namespace ZF
variable (H : ZF z w)
include H
theorem bands845 (ff : unit845 H C F) (lm : law z w (allY C) m)
    (ln : law z w (allY C) n) (ac : sub A C) (i : NN H)
    (loc : ∀ b, sub b A → ∀ t : Mass H, (∀ x, e x b → t ≤ mass H F x ∧ mass H F x ≤ t + i.fee) →
      mass H m b ≤ mass H n b) : mass H m A ≤ mass H n A := by
  have : Nonempty V := ⟨z⟩
  let P := fun k => ∀ u, grid845 z w k i.next.val u → ∀ b, sub b A →
    (∀ x r, e x b → G F x r → sub r u) → ∀ v t, G m b v → G n b t → sub v t
  have eq (k : NN H) : P k.val ↔ ∀ b, sub b A →
      (∀ x, e x b → mass H F x ≤ i.stepCut k) → mass H m b ≤ mass H n b := by
    constructor
    · intro ok b ba bd
      refine ok _ ((i.stepCode k).mpr rfl) b ba ?_ _ _
        (H.atMass lm (ba.trans ac)) (H.atMass ln (ba.trans ac))
      intro x r xb xr
      have xc := ac _ (ba _ xb)
      rw [ff.1.unique xr (H.point845 ff.1 xc) xc]
      exact bd x xb
    intro ok u c b ba bd v t bv bt
    rw [← H.valMass lm bv,← H.valMass ln bt]
    rw [(i.stepCode k).mp c] at bd
    exact ok b ba fun x xb => bd _ _ xb (H.point845 ff.1 (ac _ (ba _ xb)))
  have start : P z := by
    apply (eq 0).mpr
    intro b ba bd
    apply loc b ba 0
    intro x xb
    rw [zero_add]
    exact ⟨Mass.nn _,(bd x xb).trans (Mass.realLe ((Q.gridLe i.unitFee.pos 0 1).mpr (NN.nonneg _)))⟩
  have step (k j : V) (nk : N w k) (s : succ k j) (ok : P k) : P j := by
    let d : NN H := ⟨k,nk⟩
    rw [H.uniqueSucc s d.step]
    apply (eq d.next).mpr
    intro b ba bd
    obtain ⟨a,pa⟩ := H.sep b (fun x => ∀ r, G F x r → sub r (i.stepCut d).val) (by fm)
    have ab : sub a b := fun x xa => ((pa x).mp xa).1
    have bc := ba.trans ac
    have left := (eq d).mp ok a (ab.trans ba) fun x xa =>
      ((pa x).mp xa).2 _ (H.point845 ff.1 (bc _ (ab _ xa)))
    have right := loc _ ((H.remSub b a).trans ba) (i.stepCut d) (by
      intro x xb
      obtain ⟨t,na⟩ := (H.remDef b a x).mp xb
      refine ⟨le_of_not_ge ?_,(bd x t).trans (i.stepDiff d)⟩
      intro le
      apply na
      refine (pa x).mpr ⟨t,?_⟩
      intro r xr
      rw [ff.1.unique xr (H.point845 ff.1 (bc _ t)) (bc _ t)]
      exact le)
    rw [← H.cutAlong lm bc a,← H.cutAlong ln bc a,H.meetFull ab]
    exact add_le_add left right
  exact (eq i.next).mp (H.induct P (by unfold P; fm) start step _ i.next.nat)
    A (sub.refl _) fun x xa => (ff.2 x (ac _ xa)).trans i.stepEnd

end ZF
end
end IU842
