import IU225Heads
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

variable {s t : M.obj} {w : N M}
structure Data (A B : ListCode M) (F H : M.obj) : Prop where
  arrow : Arrow A B F
  push : Pushes A B F
  heads : Heads A B F H

namespace Data
variable (h : Data A B F H)
include h
theorem witness (u : Active M H q s) :
    ∃ a d, Rows A a ∧ roots A a d = s := by
  obtain ⟨a,b,v,_,k⟩ := takeSample h.arrow (h.heads.typical q (h.heads.range _ _ u))
  obtain ⟨y,_,e⟩ := (k s).mp u
  exact ⟨a,_,v,e⟩

theorem sub (u : Active M H q s) (hx : Has s x) : A.Pos x := by
  obtain ⟨a,d,_,rfl⟩ := h.witness u
  exact ((roots_spec _ _ _ _).mp hx).1

theorem nonempty (u : Active M H q s) : ∃ x, Has s x := by
  obtain ⟨a,d,_,rfl⟩ := h.witness u
  apply Classical.byContradiction; intro k
  apply h.heads.positive q
  have e : roots A a d = M.empty := M.ext _ _ fun z =>
    ⟨fun v => (k ⟨⟨z,roots_sub A a d z v⟩,v⟩).elim,fun v => (M.empty_spec _ v).elim⟩
  rwa [e] at u

theorem legal (pair : TwoReals M) (u : Active M H q s) (hx : Has s x) :
    Legal A B (lo x) q := by
  obtain ⟨r,pat,test⟩ := inhabit (meet (h.heads.typical q (h.heads.range _ _ u))
    (fixedTest pair h.push q (A.baseAt (lo x))))
  obtain ⟨a,v⟩ := draw_exists A r
  obtain ⟨b,k⟩ := image_exists h.arrow v
  obtain ⟨y,hy,rfl⟩ := (pat _ v _ k s).mp u
  obtain ⟨px,t,e,l⟩ := (roots_spec _ _ _ _).mp hx
  apply test _ v _ k y hy
  intro z hz
  exact ((join_l _ _).trans (sameDegree ((v.2 x px).symm.trans e))).trans (l z hz)

end Data

theorem random_le {r : Real M} (v : Draw A r a) (u : Has (roots A a b) x) :
    Under (row r x) b := by
  obtain ⟨px,t,e,l⟩ := (roots_spec _ _ _ _).mp u
  intro z hz
  exact ((join_r _ _).trans (sameDegree ((v.2 x px).symm.trans e))).trans (l z hz)

namespace Data
variable (h : Data A B F H)
include h

/-- Overlap of two attained heads forces equality of both row and head.
Only two pattern events and the indicated block pair are compared. -/
theorem unique (pair : TwoReals M) (u : Active M H q s) (v : Active M H w t)
    (hx : Has s x) (hx' : Has t x) : q = w ∧ s = t := by
  have both := meet (h.heads.typical _ (h.heads.range _ _ u))
    (h.heads.typical _ (h.heads.range _ _ v))
  obtain ⟨r,⟨l,m⟩,e,f⟩ := inhabit (meet both (meet (pairTest pair h.push q w)
    (rowCone x (B.baseAt q))))
  obtain ⟨a,ha⟩ := draw_exists A r
  obtain ⟨b,hb⟩ := image_exists h.arrow ha
  obtain ⟨y,hy,rfl⟩ := (l _ ha _ hb s).mp u
  obtain ⟨z,hz,rfl⟩ := (m _ ha _ hb t).mp v
  have eq : y = z := by
    apply Classical.byContradiction; intro ne
    exact f (e _ ha _ hb y z hy hz ne _ (random_le ha hx) (random_le ha hx'))
  subst z; exact ⟨hy.2.symm.trans hz.2,rfl⟩

/-- One labelled realization with distinct, disjoint heads within a
prescribed target row. This witness is used only to compute cardinality. -/
theorem rowSample (pair : TwoReals M) (hq : Has B.dom q) :
    ∃ a b, Pattern A B H q a b ∧
      ∀ y z, InRow B q y → InRow B q z → ∀ i,
        Has (roots A a (get b y)) i → Has (roots A a (get b z)) i → y = z := by
  obtain ⟨n,t⟩ := h.heads.bound q hq
  obtain ⟨r,l,e,f⟩ := inhabit (meet (h.heads.typical _ hq)
    (meet (pairTest pair h.push q q) (fresh n (B.baseAt q))))
  obtain ⟨a,ha⟩ := draw_exists A r
  obtain ⟨b,hb⟩ := image_exists h.arrow ha
  have pat := l _ ha _ hb
  refine ⟨a,b,pat,?_⟩
  intro y z hy hz i u v
  have lt := t _ ((pat _).mpr ⟨y,hy,rfl⟩) i u
  apply Classical.byContradiction; intro ne
  exact f i lt (e _ ha _ hb y z hy hz ne _ (random_le ha u) (random_le ha v))
end Data

end IU225.Necessity
