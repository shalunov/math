import IU845WeightedLimit
import IU845WeightSet
import IU845RowLimits
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


def iter845 (h : ZF z w) (C R m n p : V) := law z w (allY C) p ∧
  ∀ A, sub A C → ∀ F q, rows845 C R n A F → weighted845 z w C m F q →
    mass h p A = mass h q C

namespace ZF
variable (h : ZF z w)
include h

theorem iterated845 (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (pm : prob z w (allY C) C m) (pn : prob z w (allY C) C n)
    (tr : tape845 C R) : ∃ p, iter845 h C R m n p := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨W,hw⟩ := h.weightSet845 C m
  have ex (a : V) : ∃ q, ∃ F, rows845 C R n a F ∧ weighted845 z w C m F q := by
    obtain ⟨F,rf,_⟩ := h.rowsAt845 pn.1 R a
    obtain ⟨q,wq⟩ := h.weight845 ad cantor pm.1 (h.rowsUnit845 pn rf)
    exact ⟨q,F,rf,wq⟩
  let v := fun a => mass h (ex a).choose C
  have eq {a F q : V} (rf : rows845 C R n a F) (wq : weighted845 z w C m F q) :
      v a = mass h q C := by
    obtain ⟨F',rf',wq'⟩ := (ex a).choose_spec
    rw [(h.rowsAt845 pn.1 R a).unique rf' rf] at wq'
    unfold v
    rw [h.weightedEq845 pm (h.rowsUnit845 pn rf) wq' wq]
  suffices ex' : ∃ p, law z w (allY C) p ∧ ∀ a, sub a C → mass h p a = v a by
    obtain ⟨p,lp,pp⟩ := ex'
    exact ⟨p,lp,fun a ac _ _ rf wq => (pp a ac).trans (eq rf wq)⟩
  apply h.existsLaw C (fun a t => ∃ F q, rows845 C R n a F ∧ G W F q ∧ G q C t) (by fm) v
  · intro a _ t
    constructor
    · rintro ⟨F,q,rf,wf,ct⟩
      have wq := (hw F q (h.rowsUnit845 pn rf).1).mp wf
      rw [eq rf wq,h.valMass wq.1 ct]
    rintro rfl
    obtain ⟨q,F,rf,wq⟩ := ex a
    rw [eq rf wq]
    exact ⟨F,q,rf,(hw F q (h.rowsUnit845 pn rf).1).mpr wq,h.atMass wq.1 (sub.refl _)⟩
  · obtain ⟨q,F,rf,wq⟩ := ex z
    rw [eq rf wq]
    apply le_antisymm _ (Mass.nn _)
    have zero (x : V) (xc : e x C) : mass h F x ≤ 0 := by
      have sb : slice845 C R z x z := fun y =>
        ⟨fun yz => (h.empty y yz).elim,fun ⟨_,t,_,tz⟩ => (h.empty t tz).elim⟩
      rw [h.sliceVal845 pn.1 rf xc sb,h.massZero pn.1]
    simpa only [Mass.prodZero] using
      (h.upEq845 pm.1 (h.rowsUnit845 pn rf).1 wq.1).mp wq.2.1 C (.refl _) 0 zero
  · intro a b c _ _ _ dj un
    obtain ⟨p,f,ra,wp⟩ := ex a
    obtain ⟨q,g,rb,wq⟩ := ex b
    obtain ⟨r,F,rc,wr⟩ := ex c
    rw [eq ra wp,eq rb wq,eq rc wr]
    exact h.weightedSum845 pm (h.rowsUnit845 pn ra) (h.rowsUnit845 pn rb)
      (h.rowsUnit845 pn rc) wp wq wr (h.rowSum845 pn.1 tr ra rb rc dj un) (.refl _)
  intro f a ff un gr _ r bd
  obtain ⟨p,F,rf,wp⟩ := ex a
  obtain ⟨g,fg,pg⟩ := h.rowSeq845 pn ff un gr rf
  rw [eq rf wp]
  apply h.weightedLimit845 ad cantor pm fg (h.rowsUnit845 pn rf) wp r
  intro i b q ib wq
  obtain ⟨c,ic,rb⟩ := pg i b ib
  rw [← eq rb wq]
  exact bd i c ic

end ZF
end
end IU842
