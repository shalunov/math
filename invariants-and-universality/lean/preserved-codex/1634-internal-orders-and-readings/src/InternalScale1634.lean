import GroundCohen1634
import IU1772Display

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
/- The ground supplies its own GCH at every infinite initial ordinal
and the first uncountable limit cardinal. All four required successors
and the associated power graphs are then obtained internally. -/

structure Ground (M l : ZFSet.{u}) : Prop where
  axioms : GroundZF M
  transitive : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M
  nat : omega ∈ M
  natInfinite : Infinite M omega
  gch : ∀ r ∈ M, Infinite M r → GCHAt M r
  limit_mem : l ∈ M
  initial : MixedBV.Ground.Relative.Initial M l
  large : omega ∈ l
  limit : Unbounded M l
  least : ∀ t ∈ l, omega ∈ t → MixedBV.Ground.Relative.Initial M t → ¬Unbounded M t

variable {l s i j : ZFSet.{u}} (H : Ground M l)

def emptyOrder (h : Ground M l) : InternalForcing M where
  down := h.transitive
  carrier := ∅
  orderCode := ∅
  carrier_mem := h.transitive h.nat omega_zero
  order_mem := h.transitive h.nat omega_zero
  order_sub := fun _ h => (notMem_empty _ h).elim
  refl := fun p => (notMem_empty _ p.property).elim
  trans := fun _ h => (notMem_empty _ h).elim

include H in
theorem Ground.space : Space M := ground_space (emptyOrder H) H.axioms

include H in
theorem Ground.bits : digits.{u} ∈ M :=
  let he := H.transitive H.nat omega_zero
  H.space.double he (singleton_in H.space he)

theorem finite_down (h : FiniteOrdinal s) (hi : i ∈ s) : FiniteOrdinal i :=
  ⟨h.1.sub hi,h.2.2 _ hi,fun _ hj => h.2.2 _ (h.1.1 _ hi _ hj)⟩

theorem infinite_up (h : Infinite M i) (hs : Next M i s) : Infinite M s :=
  ⟨hs.2.1,fun k => h.2 (finite_down k hs.1)⟩

theorem step_eq : Step i j ↔ j = insert i i := by
  constructor
  · intro h
    exact ZFSet.ext fun z => by
      rw [mem_insert_iff,or_comm]
      exact ⟨h.2.2 z,fun e => e.elim (h.2.1 z) (fun e' => e'.symm ▸ h.1)⟩
  rintro rfl
  exact ⟨mem_insert _ _,fun _ => mem_insert_of_mem _,fun _ hz => (mem_insert_iff.mp hz).symm⟩

theorem step_inj (h : insert i i = insert j j) : i = j := by
  have hi := mem_insert i i
  have hj := mem_insert j j
  rw [h] at hi
  rw [← h] at hj
  exact (mem_insert_iff.mp hi).elim id fun a =>
    (mem_insert_iff.mp hj).elim Eq.symm fun b => (mem_asymm a b).elim

def compress (i x y : ZFSet.{u}) :=
  (x = i ∧ y = ∅) ∨ (x ∈ omega ∧ Step x y) ∨ (x ≠ i ∧ x ∉ omega ∧ y = x)

theorem compress_rel (U : Space M) (hw : omega ∈ M) (hs : s ∈ M) (hi : i ∈ M) :
    relation s i (compress i) ∈ M := by
  have hv := two hw (U.down hw omega_zero)
  have v := (hv.cons hi).cons hs
  exact relation_mem U hs hi hv
    (((Test.eq Slot.new.up (parameter v 1).up.up).and
      (Test.eq Slot.new (parameter v 3).up.up)).or
      (((Test.mem Slot.new.up (parameter v 2).up.up).and (Test.Step U Slot.new.up Slot.new)).or
        ((Test.eq Slot.new.up (parameter v 1).up.up).not.and
          ((Test.mem Slot.new.up (parameter v 2).up.up).not.and (Test.eq Slot.new Slot.new.up)))))

theorem compression (hi : i ∉ omega) (hw : omega ⊆ i) (he : s = insert i i) :
    Injects s i (relation s i (compress i)) := by
  have nn (x : ZFSet.{u}) : insert x x ≠ ∅ := by
    intro e
    have h := mem_insert x x
    rw [e] at h
    exact notMem_empty _ h
  have fn (x y z : ZFSet.{u}) (hy : compress i x y) (hz : compress i x z) : y = z := by
    simp only [compress,step_eq] at hy hz
    rcases hy with ⟨ex,rfl⟩|⟨hx,rfl⟩|⟨hx,hn,rfl⟩ <;>
      rcases hz with ⟨ez,rfl⟩|⟨ha,rfl⟩|⟨ha,hb,rfl⟩ <;> first | rfl | contradiction | subst_vars; contradiction
  refine ⟨⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro x hx
    have hy : ∃ y ∈ i, compress i x y := by
      by_cases ex : x = i
      · exact ⟨∅,hw omega_zero,.inl ⟨ex,rfl⟩⟩
      by_cases h : x ∈ omega
      · exact ⟨_,hw (omega_succ h),.inr (.inl ⟨h,step_eq.mpr rfl⟩)⟩
      have hk := hx
      rw [he,mem_insert_iff] at hk
      exact ⟨_,hk.resolve_left ex,.inr (.inr ⟨ex,h,rfl⟩)⟩
    obtain ⟨y,hy,hy'⟩ := hy
    exact ⟨y,rel_mem.mpr ⟨hx,hy,hy'⟩,fun z hz => fn _ _ _ (rel_mem.mp hz).2.2 hy'⟩
  intro x y z hx hy
  have a := (rel_mem.mp hx).2.2
  have b := (rel_mem.mp hy).2.2
  simp only [compress,step_eq] at a b
  rcases a with ⟨rfl,rfl⟩|⟨h,rfl⟩|⟨_,hp,rfl⟩ <;>
    rcases b with ⟨rfl,e⟩|⟨k,e⟩|⟨_,hq,e⟩ <;>
    first | rfl | exact step_inj e | exact (nn _ e).elim | exact (nn _ e.symm).elim |
      exact e | subst_vars; first | exact (hp omega_zero).elim | exact (hq omega_zero).elim |
        exact (hp (omega_succ k)).elim | exact (hq (omega_succ h)).elim

theorem cardinal_closed (U : Space M) (hs : s ∈ M) (hw : omega ∈ s)
    (hi : MixedBV.Ground.Relative.Initial M s) : ClosedSucc s := by
  have tr := hi.1.1
  refine ⟨tr _ hw _ omega_zero,fun a ha => ?_⟩
  by_cases h : a ∈ omega
  · exact tr _ hw _ (omega_succ h)
  have sub : omega ⊆ a := by
    intro t ht
    rcases hi.1.2.2 t (tr _ hw _ ht) a ha with e|e|e
    · exact e
    · exact (h (e ▸ ht)).elim
    exact (h (hi.1.2.1 _ hw _ ht _ e)).elim
  by_cases ne : ∃ j ∈ s, a ∈ j
  · obtain ⟨j,hj,haj,least⟩ := (hi.1.least (d := fun j => a ∈ j) ne).exists
    suffices j = insert a a by rwa [← this]
    apply ZFSet.ext
    intro t
    rw [mem_insert_iff]
    refine ⟨fun ht => ?_,fun ht => ht.elim (fun e => e.symm ▸ haj)
      (hi.1.2.1 _ hj _ haj _)⟩
    rcases hi.1.2.2 t (tr _ hj _ ht) a ha with e|e|e
    · exact .inr e
    · exact .inl e
    exact (least t ht e).elim
  have eq : s = insert a a := by
    apply ZFSet.ext
    intro t
    rw [mem_insert_iff]
    refine ⟨fun ht => ?_,fun ht => ht.elim (fun e => e.symm ▸ ha) (tr _ ha _)⟩
    rcases hi.1.2.2 t ht a ha with e|e|e
    · exact .inr e
    · exact .inl e
    exact (ne ⟨_,ht,e⟩).elim
  exact (hi.2 _ ha ⟨_,compress_rel U (U.down hs hw) hs (U.down hs ha),compression h sub eq⟩).elim

structure Levels (M l a b c t : ZFSet.{u}) : Prop where
  first : a ∈ M ∧ Next M omega a ∧ PowerSize M omega a
  second : b ∈ M ∧ Next M a b ∧ PowerSize M a b
  third : c ∈ M ∧ Next M b c ∧ PowerSize M b c
  high : t ∈ M ∧ Next M l t ∧ PowerSize M l t

include H in
theorem Ground.levels : ∃ a b c t, Levels M l a b c t := by
  obtain ⟨a,ha,h1,p1⟩ := H.gch _ H.nat H.natInfinite
  have ai := infinite_up H.natInfinite h1
  obtain ⟨b,hb,h2,p2⟩ := H.gch _ ha ai
  obtain ⟨c,hc,h3,p3⟩ := H.gch _ hb (infinite_up ai h2)
  obtain ⟨t,ht,h4,p4⟩ := H.gch _ H.limit_mem
    ⟨H.initial,fun f => H.natInfinite.2 (finite_down f H.large)⟩
  exact ⟨a,b,c,t,⟨ha,h1,p1⟩,⟨hb,h2,p2⟩,⟨hc,h3,p3⟩,⟨ht,h4,p4⟩⟩

end IU1634.Internal
