import CohenClash1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/- All possible positive membership facts for a ground rectangle.
The generic need not contain a condition forcing totality. -/
variable (B : Ground M l) {R : InternalForcing M} {G : Set R.Conditions}
  {X Y H σ : ZFSet.{u}}

def Positive (R : InternalForcing M) (H : ZFSet.{u}) (p : R.Conditions) (x y : ZFSet.{u}) :=
  pair p.val (pair x y) ∈ H

structure Matrix (R : InternalForcing M) (X Y σ H : ZFSet.{u}) : Prop where
  mem : H ∈ M
  lookup : ∀ (p : R.Conditions) x y, Positive R H p x y ↔
    x ∈ X ∧ y ∈ Y ∧ Force R p (Query R σ (pair x y)) (.mem 0 1)

include B in
theorem matrix_exists (R : InternalForcing M) (hx : X ∈ M) (hy : Y ∈ M) (hs : σ ∈ M) :
    ∃ H, Matrix R X Y σ H := by
  have m := B.space.prod hx hy
  have b := B.axioms.basic.checkFragment R
  obtain ⟨F,hF,h⟩ := checkGraph R b m
  have c := CheckFormula.correct R b.toGroundBase h.1
  have entries := (CheckFormula.entry R c (CheckFormula.canonical R b.toGroundBase h)).2.2
  let d := fun p z => ∃ a ∈ M, pair z a ∈ F ∧
    DecisionFormula.Member M R.carrier R.orderCode p a σ
  let H := relation R.carrier (prod X Y) d
  have hm : H ∈ M := by
    apply B.rel R.carrier_mem m
    unfold d
    apply existsGround
    apply Defin.conj
    · internal_def
    apply Defin.fm
    all_goals have v := R.carrier_mem
    all_goals have w := R.order_mem
    all_goals internal_def
  refine ⟨H,hm,fun p x y => ?_⟩
  unfold Positive H
  rw [rel_mem,pair_mem_prod]
  constructor
  · rintro ⟨_,⟨u,v⟩,a,_,e,l⟩
    rw [(CheckFormula.entry R c e).1] at l
    exact ⟨u,v,l⟩
  rintro ⟨u,v,l⟩
  have z := entries _ (pair_mem_prod.mpr ⟨u,v⟩)
  exact ⟨p.property,⟨u,v⟩,_,(CheckFormula.entry R c z).2.1,z,l⟩

structure Reading (R : InternalForcing M) (X Y σ H : ZFSet.{u}) : Prop
    extends Matrix R X Y σ H where
  ground : σ ∈ M
  name : HereditaryName R σ
  left : X ∈ M
  right : Y ∈ M

include B in
theorem Reading.down (h : Reading R X Y σ H) {p q : R.Conditions}
    (l : R.le q p) {x y} (d : Positive R H p x y) : Positive R H q x y := by
  obtain ⟨u,v,t⟩ := (h.lookup _ _ _).mp d
  have k := B.space.pairing (B.transitive h.left u) (B.transitive h.right v)
  exact (h.lookup _ _ _).mpr ⟨u,v,force_mono B.axioms _
    (query_names R B.axioms h.ground h.name k) l t⟩

include B in
theorem Reading.read (h : Reading R X Y σ H) (g : Generic R G) {x y} (u : x ∈ X) (v : y ∈ Y) :
    pair x y ∈ val R G σ ↔ ∃ p ∈ G, Positive R H p x y := by
  have k := B.space.pairing (B.transitive h.left u) (B.transitive h.right v)
  have a : val R G (checkName R (pair x y)) ∈ val R G σ ↔
      ∃ p ∈ G, Force R p (Query R σ (pair x y)) (.mem 0 1) :=
    forcing_truth B.axioms g (.mem 0 1) (query_names R B.axioms h.ground h.name k)
  rw [val_checkName R G g.nonempty] at a
  rw [a]
  exact ⟨fun ⟨p,hp,w⟩ => ⟨p,hp,(h.lookup p _ _).mpr ⟨u,v,w⟩⟩,
    fun ⟨p,hp,w⟩ => ⟨p,hp,((h.lookup p _ _).mp w).2.2⟩⟩


def Reports (M H p x y : ZFSet.{u}) := ∃ z ∈ M, z = pair x y ∧ pair p z ∈ H

def Collision (M H p : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ t ∈ M, ∃ y ∈ M, ¬ x = t ∧ Reports M H p x y ∧ Reports M H p t y

def Separates (R : InternalForcing M) (H : ZFSet.{u}) (p : R.Conditions) :=
  ∀ q : R.Conditions, R.le q p → ∀ x z y, Positive R H q x y → Positive R H q z y → x = z

include B in
theorem Reading.separate (h : Reading R X Y σ H) (g : Generic R G)
    (f : ∀ x t y, pair x y ∈ val R G σ → pair t y ∈ val R G σ → x = t) :
    ∃ p ∈ G, Separates R H p := by
  have m := h.mem
  have d : ZFSet.sep (Collision M H) R.carrier ∈ M :=
    B.sep R.carrier_mem (by unfold Collision Reports; internal_def)
  have truth (p) (hp : p ∈ G) {x y} (u : Positive R H p x y) : pair x y ∈ val R G σ := by
    obtain ⟨a,b,_⟩ := (h.lookup _ _ _).mp u
    exact (h.read B g a b).mpr ⟨p,hp,u⟩
  obtain ⟨p,hp,k⟩ := ground_avoid B g d (by
    intro p hp w
    obtain ⟨_,x,_,t,_,y,_,ne,⟨_,_,rfl,a⟩,_,_,rfl,b⟩ := mem_sep.mp w
    exact ne (f x t y (truth p hp a) (truth p hp b)))
  refine ⟨p,hp,fun q l x z y a b => ?_⟩
  obtain ⟨u,v,_⟩ := (h.lookup _ _ _).mp a
  obtain ⟨w,_⟩ := (h.lookup _ _ _).mp b
  have i := B.transitive h.left u
  have j := B.transitive h.left w
  have r := B.transitive h.right v
  by_contra ne
  exact k q l (mem_sep.mpr ⟨q.property,x,i,z,j,y,r,ne,
    ⟨_,B.space.pairing i r,rfl,a⟩,_,B.space.pairing j r,rfl,b⟩)

end IU1634.Internal
