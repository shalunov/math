import IU4102PrefixReadout
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Construct the actual set of all raw top-prefix classes and its
surjection. This uses no pre-supplied quotient or function choosing a
representative, and allows all rosters in X, including repetitions. -/
theorem rawQuotient (H : ZF V) {X a F : V} (A : RankLabels X a F) :
    ∃ R D p, fam R (el a) ∧ LabelQuotient X D a F p ∧
      (∀ i x y, i ∈ a → (rel R i x y ↔ x ∈ X ∧ y ∈ X ∧ LabelAgree F i x y)) ∧
      (∀ z, z ∈ D ↔ cls (el X) (meet R a) z) ∧
      ∀ x C, val p x C → ∀ y, y ∈ C ↔ y ∈ X ∧ TopAgreement F a x y := by
  obtain ⟨R,hR,eR⟩ := labelFamily H X F X a true
  have er (i x y : V) (hi : i ∈ a) : rel R i x y ↔ x ∈ X ∧ y ∈ X ∧ LabelAgree F i x y := by
    simpa only [SelectRank,ite_true] using eR i x y hi
  have eTop (x y : V) (hx : x ∈ X) (hy : y ∈ X) : meet R a x y ↔ TopAgreement F a x y :=
    ⟨fun h i hi => ((er i x y hi).mp (h i hi)).2.2,
      fun h i hi => (er i x y hi).mpr ⟨hx,hy,h i hi⟩⟩
  obtain ⟨p,gp,sp,kp,ep⟩ := classGraph (D := X) (P := R) (j := a) H
    (fun x hx i hi => (er i x x hi).mpr ⟨hx,hx,labelRefl A hi hx⟩)
    (fun x y hx hy k i hi => (er i y x hi).mpr ⟨hy,hx,labelSymm ((er i x y hi).mp (k i hi)).2.2⟩)
    (fun x y z hx _ hz k l i hi => (er i x z hi).mpr ⟨hx,hz,
      labelTrans A ((er i x y hi).mp (k i hi)).2.2 ((er i y z hi).mp (l i hi)).2.2⟩)
  obtain ⟨D,d⟩ := diagramClassSet H gp sp
  have typ : cls (el X) (meet R a) = el D := funext fun z => propext (d z).symm
  refine ⟨R,D,p,hR,⟨typ ▸ gp,typ ▸ sp,?_⟩,er,d,?_⟩
  · intro x y hx hy
    exact (kp x y hx hy).trans (eTop x y hx hy)
  · intro x C h y
    exact (ep x C h y).trans (and_congr_right (eTop x y (typed gp h).1))

/-- Whole-prefix label compatibility reduces the actual tower
identification to one concrete internal bijection from raw classes to
the relevant tower row. It is not an arbitrary injection/disconnected model. -/
theorem relabelQuotient (H : ZF V) {X D Q a F p b : V}
    (q : LabelQuotient X D a F p) (gb : graph b (el D) (row Q a))
    (sb : onto b (row Q a)) (ib : inj b) :
    ∃ D' p', (∀ x, x ∈ D' ↔ row Q a x) ∧ LabelQuotient X D' a F p' ∧
      ∀ x y, val p' x y ↔ ∃ A, val p x A ∧ val b A y := by
  obtain ⟨p',gp',ep'⟩ := chain H q.1 gb
  have sp' : onto p' (row Q a) := by
    intro y hy
    obtain ⟨A,Ay⟩ := sb y hy
    obtain ⟨x,xA⟩ := q.2.1 A (typed gb Ay).1
    exact ⟨x,(ep' x y).mpr ⟨A,xA,Ay⟩⟩
  obtain ⟨D',e⟩ := rangeSetExists H p'
  have d' (y : V) : y ∈ D' ↔ row Q a y :=
    (((e D').mpr rfl) y).trans ⟨fun ⟨x,xy⟩ => (typed gp' xy).2,sp' y⟩
  have typ : row Q a = el D' := funext fun y => propext (d' y).symm
  refine ⟨D',p',d',⟨typ ▸ gp',typ ▸ sp',?_⟩,ep'⟩
  intro x y hx hy
  refine Iff.trans ?_ (q.2.2 x y hx hy)
  constructor
  · rintro ⟨z,xz,yz⟩
    obtain ⟨A,xA,Az⟩ := (ep' x z).mp xz
    obtain ⟨B,yB,Bz⟩ := (ep' y z).mp yz
    exact ⟨A,xA,(ib B A z Bz Az) ▸ yB⟩
  · rintro ⟨A,xA,yA⟩
    obtain ⟨z,Az⟩ := total gb (typed q.1 xA).2
    exact ⟨z,(ep' x z).mpr ⟨A,xA,Az⟩,(ep' y z).mpr ⟨A,yA,Az⟩⟩

end IU4102.Native
