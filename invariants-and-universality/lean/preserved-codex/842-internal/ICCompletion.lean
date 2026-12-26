import ICOrder
import ICAdditive
import ICCompact
import ICAD

/-! Equality between the Borel bracket formulation and the usual completed
measure, defined by altering a Borel set on a Borel null set. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {m t u r s X C Y q ρ A : V} {D : V → Prop}

def brackets (m A r : V) :=
  ∃ b c, G m b r ∧ G m c r ∧ sub b A ∧ sub A c
def completed (z m A r : V) :=
  ∃ b c, G m b r ∧ G m c z ∧ ∀ x, ¬e x c → (e x b ↔ e x A)
def inverseImage (q a A : V) := ∀ x, e x A ↔ ∃ y, G q x y ∧ e y a
def pushCompleted (z w C Y q m : V) :=
  countablyAdditive z w (allY Y) m ∧ ∃ ρ, countablyAdditive z w (bor w C) ρ ∧
    ∀ a r, G m a r → ∃ A, inverseImage q a A ∧ completed z ρ A r

namespace ZF
variable (h : ZF z w)
include h

theorem nullSub (F : Field w X D) (lm : law z w D m) (az : G m a z)
    (db : D b) (ba : sub b a) : G m b z := by
  obtain ⟨r,br⟩ := lm.1.val db
  have eq := h.antisymm (h.lawMono F lm br az ba) (fun _ t => (h.empty _ t).elim)
  exact eq ▸ br

theorem differenceNull (F : Field w X D) (lm : law z w D m)
    (ar : G m a r) (br : G m b r) (ab : sub a b) :
    ∃ c, G m c z ∧ difference b a c := by
  obtain ⟨c,dc,dif⟩ := h.fieldDiff F (lm.1.typed br).1 (lm.1.typed ar).1
  obtain ⟨s,cs⟩ := lm.1.val dc
  have p := lm.2.2.1 a c b r s r ar cs br (fun t ta tc => ((dif _).mp tc).2 ta)
    (fun t => by have h' := ab t; rw [dif]; tauto)
  have eq := h.noAbsorption (lm.1.typed cs).2 p
  exact ⟨c,eq ▸ cs,dif⟩

theorem nullDelete (F : Field w X D) (lm : law z w D m)
    (ar : G m a r) (bz : G m b z) :
    ∃ c, G m c r ∧ difference a b c := by
  obtain ⟨c,dc,dif⟩ := h.fieldDiff F (lm.1.typed ar).1 (lm.1.typed bz).1
  obtain ⟨d,dd,rem⟩ := h.fieldDiff F (lm.1.typed ar).1 dc
  have dz := h.nullSub F lm bz dd (fun t => by rw [rem,dif]; tauto)
  obtain ⟨s,cs⟩ := lm.1.val dc
  have p := lm.2.2.1 c d a s z r cs dz ar (fun t tc td => ((rem _).mp td).2 tc)
    (fun t => by rw [rem,dif]; tauto)
  exact ⟨c,(h.zeroRight p (lm.1.typed cs).2).symm ▸ cs,dif⟩

theorem nullAdjoin (F : Field w X D) (lm : law z w D m)
    (ar : G m a r) (bz : G m b z) :
    ∃ c, G m c r ∧ ∀ t, e t c ↔ e t a ∨ e t b := by
  obtain ⟨c,dc,un⟩ := h.fieldUnion F (lm.1.typed ar).1 (lm.1.typed bz).1
  obtain ⟨d,dd,rem⟩ := h.fieldDiff F (lm.1.typed bz).1 (lm.1.typed ar).1
  have dz := h.nullSub F lm bz dd (fun t => by rw [rem]; tauto)
  obtain ⟨s,cs⟩ := lm.1.val dc
  have p := lm.2.2.1 a d c r z s ar dz cs (fun t ta td => ((rem _).mp td).2 ta)
    (fun t => by rw [un,rem]; tauto)
  exact ⟨c,h.zeroRight p (lm.1.typed ar).2 ▸ cs,un⟩

theorem brackets_iff_completed (F : Field w X D) (lm : law z w D m) (inc : sub A X) :
    brackets m A r ↔ completed z m A r := by
  constructor
  · rintro ⟨b,c,br,cr,bA,Ac⟩
    obtain ⟨d,dz,dif⟩ := h.differenceNull F lm br cr (bA.trans Ac)
    exact ⟨b,d,br,dz,fun x nd => ⟨bA x,fun xa => by
      by_contra nb; exact nd ((dif _).mpr ⟨Ac x xa,nb⟩)⟩⟩
  · rintro ⟨b,c,br,cz,eq⟩
    obtain ⟨a,ar,dif⟩ := h.nullDelete F lm br cz
    obtain ⟨d,dr,un⟩ := h.nullAdjoin F lm br cz
    refine ⟨a,d,ar,dr,fun x xa => ?_,fun x xa => ?_⟩
    · obtain ⟨xb,nc⟩ := (dif x).mp xa
      exact (eq x nc).mp xb
    · have _cx := inc x xa
      exact (un x).mpr (or_iff_not_imp_right.mpr fun nc => (eq x nc).mpr xa)

theorem completedUnique (F : Field w X D) (lm : law z w D m) (inc : sub A X)
    (ar : completed z m A r) (as' : completed z m A s) : r = s := by
  obtain ⟨a,b,ra,rb,aA,Ab⟩ := (h.brackets_iff_completed F lm inc).mpr ar
  obtain ⟨c,d,sc,sd,cA,Ad⟩ := (h.brackets_iff_completed F lm inc).mpr as'
  exact h.antisymm (h.lawMono F lm ra sd (aA.trans Ad)) (h.lawMono F lm sc rb (cA.trans Ab))

theorem inverseExists (fq : fn q (members C) (members Y)) (a : V) :
    ∃ A, inverseImage q a A := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨A,hA⟩ := h.sep C (fun x => ∃ y, G q x y ∧ e y a) (by fm)
  exact ⟨A,fun x => (hA x).trans (and_iff_right_of_imp fun ⟨_,xy,_⟩ => (fq.typed xy).1)⟩

theorem rep_iff_pushCompleted (fq : fn q (members C) (members Y)) :
    rep z w C Y q m ↔ pushCompleted z w C Y q m := by
  have F := h.borelField C
  unfold pushCompleted
  simp only [← h.law_iff_countablyAdditive (h.fullField Y),
    ← h.law_iff_countablyAdditive F]
  have inside {a A : V} (ia : inverseImage q a A) : sub A C := by
    intro x xa
    obtain ⟨_,xy,_⟩ := (ia x).mp xa
    exact (fq.typed xy).1
  constructor
  · rintro ⟨lm,ρ,lr,ev⟩
    refine ⟨lm,ρ,lr,?_⟩
    intro a r ar
    obtain ⟨A,ia⟩ := h.inverseExists fq a
    obtain ⟨b,c,br,cr,bc⟩ := ev a r ar
    refine ⟨A,ia,(h.brackets_iff_completed F lr (inside ia)).mp ⟨b,c,br,cr,?_,?_⟩⟩
    · intro x xb
      obtain ⟨y,xy⟩ := fq.val ((lr.1.typed br).1.1 x xb)
      exact (ia _).mpr ⟨y,xy,(bc x y xy).1 xb⟩
    · intro x xa
      obtain ⟨y,xy,ya⟩ := (ia _).mp xa
      exact (bc x y xy).2 ya
  · rintro ⟨lm,ρ,lr,ev⟩
    refine ⟨lm,ρ,lr,?_⟩
    intro a r ar
    obtain ⟨A,ia,ca⟩ := ev a r ar
    obtain ⟨b,c,br,cr,ba,ac⟩ := (h.brackets_iff_completed F lr (inside ia)).mpr ca
    refine ⟨b,c,br,cr,?_⟩
    intro x y xy
    refine ⟨?_,fun ya => ac _ ((ia _).mpr ⟨y,xy,ya⟩)⟩
    intro xb
    obtain ⟨v,xv,va⟩ := (ia _).mp (ba x xb)
    exact fq.unique xv xy (fq.typed xy).1 ▸ va
end ZF
end IU842
