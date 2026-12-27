import IU1772StoppedBank
import IU1772GroundCut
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
/-! Exact carrier and order readouts, and strict conditions in the product. -/
variable {X Y n t e : ZFSet.{u}}

def PrepGraph (M D L V T E p : ZFSet.{u}) :=
  p ∈ M ∧ (∀ z ∈ p, ∃ i ∈ D, ∃ x, z = pair i x ∧ Admit M L V T E i x) ∧
    ∀ i ∈ D, ∃! x, pair i x ∈ p

def PrepLe (M D p q : ZFSet.{u}) :=
  ∀ i ∈ D, ∀ x y : ZFSet.{u}, pair i x ∈ p → pair i y ∈ q → Stronger M x y

def marked (i : ZFSet.{u}) := pack {i} {pair i i} {i} {pair i i}

theorem mark_payload (hi : i ∈ t) :
    payload t {pair i i} i = ({i} : ZFSet.{u}) := by
  apply ZFSet.ext
  intro a
  rw [payload_iff,mem_singleton,mem_singleton,pair_inj]
  exact ⟨fun h => h.2.2,by rintro rfl; exact ⟨hi,rfl,rfl⟩⟩

theorem mark_tier (W : Space M) (hd : D ∈ M) (ho : OrdinalSet D) (dn : D ∈ n)
    (hi : i ∈ D) (it : i ∈ t) (ie : i ∈ e) :
    Tier M e t n {i} {pair i i} := by
  have m := W.down hd hi
  have h := SmallIn.single W hd ho dn hi
  refine ⟨single_sub ie,?_,h,?_⟩
  · intro z hz
    rw [mem_singleton.mp hz]
    exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,it⟩
  · intro j _
    by_cases eq : j = i
    · subst j
      rw [mark_payload it]
      exact ⟨singleton_mem W m,h⟩
    · have eq' : payload t {pair i i} j = ∅ :=
        (eq_empty _).mpr fun _ k => eq (pair_inj.mp (mem_singleton.mp (payload_iff.mp k).2)).1
      rw [eq']
      exact ⟨empty_mem W hd,SmallIn.empty (empty_mem W hd) ho dn⟩

theorem mark_strict : ¬ Stronger M (occupied i) (marked i) := by
  intro h
  have k := (rows_iff.mp (rows_iff.mp h).2.2.2.2).2.2.2.2.1.1
  exact notMem_empty _ (k (mem_singleton.mpr rfl))

namespace Data
variable (d : Data M D L V T E J X Y)
include d

theorem carrier :
    p ∈ d.bank.forcing.carrier ↔ PrepGraph M D L V T E p := by
  rw [d.bank.carrier_read]
  constructor
  · rintro ⟨hp,h,k⟩
    refine ⟨hp,?_,h.2⟩
    intro z hz
    obtain ⟨i,hi,x,_,rfl⟩ := mem_prod.mp (h.1 hz)
    exact ⟨i,hi,x,rfl,(rel_pair.mp (k hz)).2.2⟩
  · rintro ⟨hp,h,k⟩
    refine ⟨hp,⟨?_,k⟩,?_⟩
    · intro z hz
      obtain ⟨i,hi,x,rfl,l⟩ := h z hz
      exact pair_mem_prod.mpr ⟨hi,d.enclosed l⟩
    · intro z hz
      obtain ⟨i,hi,x,rfl,l⟩ := h z hz
      exact rel_pair.mpr ⟨hi,d.enclosed l,l⟩

theorem order :
    pair p q ∈ d.bank.forcing.orderCode ↔
      PrepGraph M D L V T E p ∧ PrepGraph M D L V T E q ∧ PrepLe M D p q := by
  rw [← d.carrier,← d.carrier, d.bank.order_read,d.bank.carrier_read,d.bank.carrier_read]
  refine and_congr_right fun hp => and_congr_right fun hq => ?_
  constructor
  · intro h i hi x y a b
    have hx := (pair_mem_prod.mp (hp.2.1.1 a)).2
    have hy := (pair_mem_prod.mp (hq.2.1.1 b)).2
    exact ((leBank_iff d.space d.res hi hx hy).mp (h _ hi _ hx _ hy a b)).2.2
  · intro h i hi x hx y hy a b
    exact (leBank_iff d.space d.res hi hx hy).mpr ⟨hp.2.2 a,hq.2.2 b,h i hi x y a b⟩

theorem vacancies (hi : i ∈ D) (l : Labels L V T E i n t e) :
    Prep M n t e vacant ∧ Prep M n t e (occupied i) ∧ Prep M n t e (marked i) := by
  obtain ⟨dn,reg,nt,te⟩ := d.true_labels hi l
  have od := reg.1.1.sub dn
  have dt := nt.2.1.1.1 _ nt.1 _ dn
  have it := nt.2.1.1.1 _ dt _ hi
  have ie := te.2.1.1.1 _ te.1 _ it
  have m := empty_mem d.space d.dom
  have mi := d.space.down d.dom hi
  have s := singleton_mem d.space mi
  have a := singleton_mem d.space (d.space.pairing mi mi)
  have eu : Tier M e t t ∅ ∅ :=
    blank m od dt (fun _ k => (notMem_empty _ k).elim) (SmallIn.empty m od dt)
  have el : Tier M e t n ∅ ∅ :=
    blank m od dn (fun _ k => (notMem_empty _ k).elim) (SmallIn.empty m od dn)
  have lo : Tier M e t n {i} ∅ :=
    blank m od dn (single_sub ie) (SmallIn.single d.space d.dom od dn hi)
  exact ⟨rows_iff.mpr ⟨m,m,m,m,eu,el,fun _ h => h⟩,rows_iff.mpr ⟨m,m,s,m,eu,lo,fun _ h => h⟩,
    rows_iff.mpr ⟨s,a,s,a,mark_tier d.space d.dom od dt hi it ie,
      mark_tier d.space d.dom od dn hi it ie,fun _ h => h⟩⟩

theorem default_mem : prod D {vacant} ∈ d.bank.forcing.carrier := by
  have m := empty_mem d.space d.dom
  have z : pair ∅ ∅ ∈ prod X Y :=
    pair_mem_prod.mpr ⟨(d.supports.2 _).mpr ⟨m,fun _ h => (notMem_empty _ h).elim⟩,
      (d.incidences.2 _).mpr ⟨m,fun _ h => (notMem_empty _ h).elim⟩⟩
  apply d.bank.constant (pair_mem_prod.mpr ⟨z,z⟩)
  intro i hi
  obtain ⟨n,t,e,l⟩ := d.labels hi
  exact (d.choice_iff hi l).mpr (d.vacancies hi l).1

def initial : d.bank.forcing.Conditions :=
  ⟨_,d.default_mem⟩

theorem top (p : d.bank.forcing.Conditions) : d.bank.forcing.le p d.initial := by
  refine d.order.mpr ⟨d.carrier.mp p.property,d.carrier.mp d.initial.property,?_⟩
  intro i hi x y a b
  obtain ⟨n,t,e,l⟩ := d.labels hi
  have h := (d.choice_iff hi l).mp ((graph_iff.mp p.property).2.2 a)
  rw [mem_singleton.mp (pair_mem_prod.mp b).2]
  exact vacant_top h (empty_mem d.space d.dom)

theorem strict_slot (hi : i ∈ D) :
    let P := d.bank.forcing
    ∃ p q : P.Conditions,
      p.val = put D (reservoir X Y) i (occupied i) d.initial.val ∧
      q.val = put D (reservoir X Y) i (marked i) d.initial.val ∧
      P.le q p ∧ ¬ P.le p q ∧ P.le p d.initial ∧ ¬ P.le d.initial p := by
  obtain ⟨n,t,e,l⟩ := d.labels hi
  obtain ⟨_,oc,mk⟩ := d.vacancies hi l
  let x : (d.bank.site hi).Conditions := ⟨_,(d.site_iff hi l).mpr oc⟩
  let y : (d.bank.site hi).Conditions := ⟨_,(d.site_iff hi l).mpr mk⟩
  let p := d.bank.update hi d.initial x
  let q := d.bank.update hi d.initial y
  have strict : Stronger M (marked i) (occupied i) := by
    obtain ⟨a,f,b,g,_⟩ := rows_iff.mp mk
    obtain ⟨c,h,r,k,_⟩ := rows_iff.mp oc
    have lock : Lock {i} {pair i i} {i} ∅ := by
      refine ⟨fun _ w => w,fun _ w => (notMem_empty _ w).elim,?_⟩
      intro u hu v hv ne
      exact (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
    exact rows_iff.mpr ⟨a,f,b,g,rows_iff.mpr ⟨c,h,r,k,
      ⟨fun _ w => (notMem_empty _ w).elim,fun _ w => (notMem_empty _ w).elim,
        fun _ w => (notMem_empty _ w).elim⟩,lock⟩⟩
  refine ⟨p,q,rfl,rfl,?_,?_,d.top p,?_⟩
  · refine d.order.mpr ⟨d.carrier.mp q.property,d.carrier.mp p.property,?_⟩
    intro j hj a b f g
    by_cases h : j = i
    · subst j
      rw [put_here.mp f,put_here.mp g]
      exact strict
    · have ha := (pair_mem_prod.mp ((graph_iff.mp q.property).2.1.1 f)).2
      have hb := (pair_mem_prod.mp ((graph_iff.mp p.property).2.1.1 g)).2
      exact (d.order.mp (d.top d.initial)).2.2 _ hj _ _
        ((put_away hj h ha).mp f) ((put_away hj h hb).mp g)
  · intro h
    exact mark_strict ((d.order.mp h).2.2 i hi _ _ (put_here.mpr rfl) (put_here.mpr rfl))
  · intro h
    exact occupied_strict ((d.order.mp h).2.2 i hi _ _
      (pair_mem_prod.mpr ⟨hi,mem_singleton.mpr rfl⟩) (put_here.mpr rfl))

end Data

end MixedBV.Ground.Relative.Native
end
