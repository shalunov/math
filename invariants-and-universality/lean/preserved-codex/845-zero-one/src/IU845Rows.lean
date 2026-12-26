import IU845LevelLimits
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


def ev845 (R x y t : V) := ∃ p, op x y p ∧ G R p t
def tape845 (C R : V) := fn R (box C C) (members C)
def slice845 (C R A x b : V) :=
  ∀ y, e y b ↔ e y C ∧ ∃ t, ev845 R x y t ∧ e t A
def rows845 (C R m A F : V) := fn F (members C) (fun y => y = y) ∧
  ∀ x v, G F x v → ∃ b, slice845 C R A x b ∧ G m b v

theorem slice845.subset (v : slice845 C R A x b) : sub b C := fun _ t => ((v _).mp t).1

namespace ZF
variable (h : ZF z w)
include h

theorem evOne845 (tr : tape845 C R) (e₁ : ev845 R x y a) (e₂ : ev845 R x y b) : a = b := by
  obtain ⟨p,o,pa⟩ := e₁
  obtain ⟨q,v,qb⟩ := e₂
  rw [h.opSingle v o] at qb
  exact tr.unique pa qb (tr.typed pa).1

theorem evAt845 (tr : tape845 C R) (xc : e x C) (yc : e y C) :
    ∃ t, ev845 R x y t ∧ e t C := by
  obtain ⟨p,o⟩ := h.opExists x y
  obtain ⟨t,pt⟩ := tr.val ⟨x,y,xc,yc,o⟩
  exact ⟨t,⟨p,o,pt⟩,(tr.typed pt).2⟩

theorem sliceAt845 (C R A x : V) : ∃ b, slice845 C R A x b := by
  have : Nonempty V := ⟨z⟩
  exact h.sep C (fun y => ∃ t, ev845 R x y t ∧ e t A) (by fm)

theorem sliceEq845 (a₁ : slice845 C R A x a) (b₁ : slice845 C R A x b) : a = b :=
  h.ext fun y => (a₁ y).trans (b₁ y).symm

theorem sliceVal845 (lm : law z w (allY C) m) (rf : rows845 C R m A F)
    (xc : e x C) (sb : slice845 C R A x b) : mass h F x = mass h m b := by
  obtain ⟨v,xv⟩ := rf.1.val xc
  obtain ⟨a,sa,av⟩ := rf.2 _ _ xv
  rw [h.sliceEq845 sa sb] at av
  have arg : G F x (mass h m b).val := by rw [h.valMass lm av];exact xv
  have u : ∃ t : Mass h, G F x t.val := ⟨_,arg⟩
  unfold mass at *
  rw [dite_eq_left u]
  exact Mass.ext (rf.1.unique u.choose_spec arg xc)

theorem rowsUnit845 (pm : prob z w (allY C) C m) (rf : rows845 C R m A F) :
    unit845 h C F := by
  refine ⟨⟨?_,rf.1.2⟩,?_⟩
  · intro p hp
    obtain ⟨x,y,xc,_,o⟩ := rf.1.1 _ hp
    obtain ⟨_,_,by'⟩ := rf.2 x y ⟨p,hp,o⟩
    exact ⟨x,y,xc,(pm.1.1.typed by').2,o⟩
  intro x xc
  obtain ⟨b,sb⟩ := h.sliceAt845 C R A x
  rw [h.sliceVal845 pm.1 rf xc sb]
  exact (h.massMono pm.1 sb.subset (.refl _)).trans (h.massOne pm).le

theorem rowsAt845 (lm : law z w (allY C) m) (R A : V) : ∃! F, rows845 C R m A F := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨F,ff,pf⟩ := h.assign C (fun x v => ∃ b, slice845 C R A x b ∧ G m b v)
    (by fm) (fun y => y = y) (by
      intro x _
      obtain ⟨b,sb⟩ := h.sliceAt845 C R A x
      refine ⟨_,⟨b,sb,h.atMass lm sb.subset⟩,?_⟩
      rintro v ⟨a,sa,av⟩
      rw [h.sliceEq845 sa sb] at av
      exact (h.valMass lm av).symm) (fun _ _ _ _ => rfl)
  exact ⟨F,⟨ff,fun x v xv => ((pf x v).mp xv).2⟩,
    fun _ rg => h.fnExt rg.1 ff fun x y xy => (pf _ _).mpr ⟨(rg.1.typed xy).1,rg.2 x y xy⟩⟩

end ZF
end
end IU842
