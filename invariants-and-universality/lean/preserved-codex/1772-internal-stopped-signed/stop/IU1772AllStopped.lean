import IU1772NativeMaps
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}

/-! §17.7.2, ground preparation checkpoint (S = D).
No extension property or existence of a generic is assumed for the product. -/

theorem Stronger.antisymm (h : Stronger M p q) (k : Stronger M q p) : p = q := by
  obtain ⟨a,_,f,_,b,_,g,_,rfl,c,_,m,_,d,_,l,_,rfl,up,lo⟩ := h
  obtain ⟨_,_,_,_,u,v⟩ := rows_iff.mp (rows_iff.mp k).2.2.2.2
  have eq {x y : ZFSet.{u}} (r : x ⊆ y) (s : y ⊆ x) : x = y :=
    ZFSet.ext fun _ => ⟨fun h => r h,fun h => s h⟩
  rw [eq up.1 u.1,eq up.2.1 u.2.1,eq lo.1 v.1,eq lo.2.1 v.2.1]

theorem Data.antisymm {X Y : ZFSet.{u}} (d : Data M D L V T E J X Y)
    (p q : d.bank.forcing.Conditions) (h : d.bank.forcing.le p q) (k : d.bank.forcing.le q p) :
    p = q := by
  have hp := graph_iff.mp p.property
  have hq := graph_iff.mp q.property
  apply Subtype.ext
  apply graph_ext hp.2.1.1 hq.2.1.1
  intro i hi x _
  have eq {a b : ZFSet.{u}} (e : pair i a ∈ p.val) (f : pair i b ∈ q.val) : a = b :=
    ((d.order.mp h).2.2 i hi _ _ e f).antisymm ((d.order.mp k).2.2 i hi _ _ f e)
  constructor
  · intro e
    obtain ⟨_,_,f⟩ := hq.valAt hi
    rwa [eq e f]
  · intro f
    obtain ⟨_,_,e⟩ := hp.valAt hi
    rwa [← eq e f]

theorem index_nonempty (h : Hyp M D L) (s : Scale M D L V) : ∃ i, i ∈ D := by
  have hl : ∃ j, j ∈ L := by
    by_contra k
    apply h.singular.1.2
    exact ⟨h.singular.1.1.1,fun ⟨j,hj,_⟩ => (k ⟨j,hj⟩).elim,fun j hj => (k ⟨j,hj⟩).elim⟩
  obtain ⟨j,hj⟩ := hl
  obtain ⟨i,hi,_⟩ := s.1.2.2 j hj
  exact ⟨i,hi⟩

/-- All preparation sites, with the actual tables constructed in the same M.
The data witness contains only the scale, tables, ground powers and their
ground prerequisites. The forcing and all its maps are defined from those. -/
theorem stopped_product (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (hv : V ∈ M) (s : Scale M D L V) :
    ∃ T E J X Y, ∃ d : Data M D L V T E J X Y,
      let P := d.bank.forcing
      Table M D L V D T E J ∧
      (∀ p, p ∈ P.carrier ↔ PrepGraph M D L V T E p) ∧
      (∀ p q, pair p q ∈ P.orderCode ↔
        PrepGraph M D L V T E p ∧ PrepGraph M D L V T E q ∧ PrepLe M D p q) ∧
      (∀ p : P.Conditions, P.le p d.initial) ∧
      (∀ p q : P.Conditions, P.le p q → P.le q p → p = q) ∧
      (∃ p q : P.Conditions, P.le q p ∧ ¬ P.le p q ∧ P.le p d.initial ∧ ¬ P.le d.initial p) ∧
      (∀ i, ∀ hi : i ∈ D, ∃ n t e, Labels L V T E i n t e ∧ D ∈ n ∧ Regular M n ∧
        Next M n t ∧ Next M t e ∧
        (∀ x, x ∈ (d.bank.site hi).carrier ↔ Prep M n t e x) ∧
        (∀ x y, pair x y ∈ (d.bank.site hi).orderCode ↔
          Prep M n t e x ∧ Prep M n t e y ∧ Stronger M x y) ∧
        (∀ p : P.Conditions, ∀ x : (d.bank.site hi).Conditions,
          (d.bank.site hi).le x (d.bank.read hi p) →
            P.le (d.bank.update hi p x) p ∧ d.bank.read hi (d.bank.update hi p x) = x)) ∧
      (∀ H, ∀ hh : H ∈ M, ∀ hs : H ⊆ D,
        Nonempty (Node P ≃o Node (d.bank.left hh hs) × Node (d.bank.right hh))) ∧
      (∀ G : Set P.Conditions, Generic P G →
        (∀ i, ∀ hi : i ∈ D, Generic (d.bank.site hi) (d.bank.read hi '' G)) ∧
        (∀ H, ∀ hh : H ∈ M, ∀ hs : H ⊆ D,
          Generic (d.bank.left hh hs) (d.bank.project hh hs '' G))) := by
  obtain ⟨T,E,J,X,Y,d⟩ := prepare (spaceFrom B down h.index) h.index h.bound
    h.singular.1.1.1 hv s
  obtain ⟨i,hi⟩ := index_nonempty h s
  obtain ⟨p,q,_,_,k⟩ := d.strict_slot hi
  refine ⟨T,E,J,X,Y,d,d.table,fun _ => d.carrier,fun _ _ => d.order,d.top,d.antisymm,
    ⟨p,q,k⟩,?_,fun _ hh hs => ⟨d.bank.factor hh hs⟩,
    fun _ g => ⟨fun _ hj => d.bank.site_generic hj g,fun _ hh hs => d.bank.project_generic hh hs g⟩⟩
  intro j hj
  obtain ⟨n,t,e,l⟩ := d.labels hj
  obtain ⟨a,b,c,f⟩ := d.true_labels hj l
  exact ⟨n,t,e,l,a,b,c,f,fun _ => d.site_iff hj l,fun _ _ => d.order_iff hj l,
    d.bank.update_complete hj⟩

/-- The exact remaining equivalence at this constructed order. This
specialization discharges neither side. Mixed choices require additional
continuation factors before applying the general criterion there. -/
theorem Data.stopped_criterion {X Y : ZFSet.{u}} (d : Data M D L V T E J X Y)
    (B : GroundZF M) {G : Set d.bank.forcing.Conditions} (hG : Generic d.bank.forcing G) :
    let P := d.bank.forcing
    (Preserves M (extension P G) ∧ Scale (extension P G) D L V ∧
      Table (extension P G) D L V D T E J ∧ Display (extension P G) D V J) ↔
    (¬ Forbidden B P G ∧ ∃ p ∈ G, Force P p
      (triple (Code.old B P d.dom) (Code.old B P d.values) (Code.old B P d.table.selected.1))
      (displayCode (ground_space P B))) :=
  target_iff B hG d.dom d.bound d.values d.scale d.table

end MixedBV.Ground.Relative.Native
end
