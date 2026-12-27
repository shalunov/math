import IU13B1Lift
import IU13B1MeasureRows

/-! Upward preservation of a measurable cardinal for every small
presentation in any of the actual quotient extensions. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G) {k U : M.obj}

theorem checked_homogeneous (o : M.Ordinal k) (w : M.mem M.omega k)
    (h : Ultra M k U) (small : Small M k A.carrier) :
    Homogeneous (extension A g) (check A g k) (check A g U) := by
  intro d hd R
  obtain ⟨j,hj,rfl⟩ := (old_members A g k d).mp hd
  obtain ⟨I,t,D,q⟩ := MeasureRows.rows A g R j k
  have sm : Small M k I := small_product o w ⟨j,hj,M.refl_bound _⟩ small t
  obtain ⟨X,v,u⟩ := rows_small h.toBase h.homogeneous sm D
  refine ⟨check A g X,(old_iff A g _ _).mpr v,?_⟩
  intro i hi x y hx hy
  obtain ⟨l,hl,rfl⟩ := (old_members A g j i).mp hi
  obtain ⟨a,ha,rfl⟩ := (old_members A g X x).mp hx
  obtain ⟨b,hb,rfl⟩ := (old_members A g X y).mp hy
  refine (q _ hl _ (h.sets X v _ ha)).trans
    (Iff.trans ?_ (q _ hl _ (h.sets X v _ hb)).symm)
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  exact u _ ((product_entry t l p).mpr ⟨hl,(A.valid p).mpr (g.valid p hp)⟩) _ _ ha hb

theorem measurable_upward (h : Measurable M k) (small : Small M k A.carrier) :
    Measurable (extension A g) (check A g k) := by
  obtain ⟨c,w,U,v⟩ := h
  let e : Inclusion M (extension A g) :=
    ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
  have ew : (extension A g).mem (extension A g).omega (e.j k) := by
    rw [← e.natural]
    exact (e.mem _ _).mpr w
  exact measurable_of_base (base_image e v.toBase)
    (checked_homogeneous A g c.1 w v small) (ord_image e c.1) ew

end IU13B1.Large
