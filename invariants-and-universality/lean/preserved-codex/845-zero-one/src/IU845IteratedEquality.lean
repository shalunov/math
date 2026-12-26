import IU845Iterated
import IU845Weave
import ICLawEquality
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


namespace ZF
variable (h : ZF z w)
include h

theorem rectValue845 (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (pm : prob z w (allY C) C m) (pn : prob z w (allY C) C n)
    (tr : tape845 C R) (it : iter845 h C R m n p) (ac : sub a C) (bc : sub b C)
    (ax : sub A C)
    (rect : ∀ x y t, e x C → e y C → ev845 R x y t → (e t A ↔ e x a ∧ e y b)) :
    mass h p A = mass h m a * mass h n b := by
  obtain ⟨F,rf,_⟩ := h.rowsAt845 pn.1 R A
  have fu := h.rowsUnit845 pn rf
  have L (x : V) (xa : e x a) : mass h F x = mass h n b := by
    apply h.sliceVal845 pn.1 rf (ac _ xa)
    intro y
    constructor
    · intro yb
      obtain ⟨t,et,_⟩ := h.evAt845 tr (ac _ xa) (bc _ yb)
      exact ⟨bc _ yb,t,et,(rect _ _ _ (ac _ xa) (bc _ yb) et).mpr ⟨xa,yb⟩⟩
    rintro ⟨yc,t,et,ta⟩
    exact ((rect _ _ _ (ac _ xa) yc et).mp ta).2
  have D (x : V) (xd : e x (h.remove C a)) : mass h F x ≤ 0 := by
    obtain ⟨xc,na⟩ := (h.remDef _ _ _).mp xd
    have sb : slice845 C R A x z := by
      intro y
      refine ⟨fun yz => (h.empty _ yz).elim,?_⟩
      rintro ⟨yc,t,et,ta⟩
      exact (na ((rect _ _ _ xc yc et).mp ta).1).elim
    rw [h.sliceVal845 pn.1 rf xc sb,h.massZero pn.1]
  obtain ⟨q,wq⟩ := h.weight845 ad cantor pm.1 fu
  have eq := le_antisymm
    ((h.upEq845 pm.1 fu.1 wq.1).mp wq.2.1 a ac (mass h n b) fun x xa => (L x xa).le)
    ((h.downEq845 pm.1 fu.1 wq.1).mp wq.2.2 a ac (mass h n b) fun x xa => (L x xa).ge)
  have zero := (h.upEq845 pm.1 fu.1 wq.1).mp wq.2.1 _ (h.remSub C a) 0 D
  rw [Mass.prodZero] at zero
  rw [it.2 _ ax _ _ rf wq,← h.cutAlong wq.1 (sub.refl _) a,h.meetFull ac,
    le_antisymm zero (Mass.nn _),add_zero,eq]

theorem interchange845 (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (pm : prob z w (allY C) C m) (pn : prob z w (allY C) C n)
    (ig : inj g (box w w) (N w)) (ij : i ≠ j)
    (jr : joined845 C g i j R) (js : joined845 C g j i s)
    (ip : iter845 h C R m n p) (iq : iter845 h C s n m q) : p = q := by
  apply h.cylDetermine ad cantor ip.1 iq.1
  intro k d A r t _ cy pr qt
  obtain ⟨a,b,ac,bc,rect⟩ := h.rect845 ig ij jr cy
  have ax := (ip.1.1.typed pr).1
  have rev (y x t : V) (yc : e y C) (xc : e x C) (ey : ev845 s y x t) :
      e t A ↔ e y b ∧ e x a :=
    (rect _ _ _ xc yc ((jr.2 _ _ _ xc yc).mpr
      (weaveRev845 ((js.2 _ _ _ yc xc).mp ey)))).trans and_comm
  rw [← h.valMass ip.1 pr,← h.valMass iq.1 qt,h.rectValue845 ad cantor pm pn jr.1 ip ac bc ax rect,
    h.rectValue845 ad cantor pn pm js.1 iq bc ac ax rev,Mass.prodComm]

end ZF
end
end IU842
