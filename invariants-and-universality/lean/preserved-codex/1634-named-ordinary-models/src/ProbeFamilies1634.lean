import GroundFibres1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t D H σ : ZFSet.{u}} {P : Plain M a b c}

def TopRel (P : Plain M a b c) :=
  relation P.full.carrier P.full.carrier (TopBelow M b)
def Probes (P : Plain M a b c) (p H : ZFSet.{u}) :=
  relation a P.full.carrier (fun j q => Normal M q ∧ pair q p ∈ P.full.orderCode ∧
    ∃ y ∈ M, Reports M H q j y)
def ProbeOrder (P : Plain M a b c) (p H : ZFSet.{u}) :=
  relation (Probes P p H) (Probes P p H) (fun x y => x = y ∨
    ∃ i ∈ M, ∃ r ∈ M, ∃ j ∈ M, ∃ s ∈ M, x = pair i r ∧ y = pair j s ∧
      pair r s ∈ TopRel P ∧ (i = j → ¬ CompatibleAt M P.full.carrier P.full.orderCode r s))

include B in
theorem probes_in (v : Levels M l a b c t) (p : P.full.Conditions) (hm : H ∈ M) :
    Ranked M (Probes P p.val H) ∧ ProbeOrder P p.val H ∈ M := by
  have bm := v.second.1
  have cm := P.full.carrier_mem
  have pm := P.full.down cm p.property
  have om := P.full.order_mem
  have tm : TopRel P ∈ M := by
    have w := two bm bm
    have t := (w.cons cm).cons cm
    exact relation_mem B.space cm cm w (Test.ex (Test.ex
      ((topRowTest B.space Slot.new.up.up.up Slot.new.up).and
        ((topRowTest B.space Slot.new.up.up Slot.new).and
          (rowLeTest B.space (parameter t 2).up.up.up.up Slot.new.up Slot.new)))))
  have xm : Probes P p.val H ∈ M := B.rel v.first.1 cm (by unfold Normal Pieces Reports; internal_def)
  have k := (v.steps B).2.1.base
  have r := Ranked.mul B (k.rank k.mem (B.idBound k.mem)) (plain_chain B v P).ranked
  exact ⟨Ranked.subset B r xm (by intro x t; unfold Probes relation at t; exact (mem_sep.mp t).1),
    B.rel xm xm (by unfold CompatibleAt; internal_def)⟩

variable {p i j r s : ZFSet.{u}}

theorem probe_order_read (m : pair (pair i r) (pair j s) ∈ ProbeOrder P p H) :
    (i = j ∧ r = s) ∨ (TopBelow M b r s ∧
      (i = j → ¬ CompatibleAt M P.full.carrier P.full.orderCode r s)) := by
  rcases (rel_mem.mp m).2.2 with e|⟨_,_,_,_,_,_,_,_,e,f,a,k⟩
  · exact .inl (pair_inj.mp e)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp f
  exact .inr ⟨(rel_mem.mp a).2.2,k⟩

include B in
theorem probe_top (m : pair (pair i r) (pair j s) ∈ ProbeOrder P p H) : TopBelow M b r s := by
  rcases probe_order_read m with ⟨_,rfl⟩|d
  · have u := (rel_mem.mp (rel_mem.mp m).1).2.1
    exact top_mono B ⟨_,u⟩ ⟨_,u⟩ (P.full.refl _)
  exact d.1

include B in
theorem probes_small (v : Levels M l a b c t) (dm : D ∈ M) (sub : D ⊆ Probes P p H)
    (d : LinearOn (ProbeOrder P p H) D) : Below M D a := by
  have k := (v.steps B).2.1.base
  refine fibre_bound B k (k.self B) (plain_chain B v P).ranked dm
    (by intro x t; have w := sub t; unfold Probes relation at w; exact (mem_sep.mp w).1) ?_
  intro i _ E em e
  have h {x} (u : x ∈ E) := ((e _).mp u).2
  apply thin_bound B v em
  · refine ⟨fun _ t => ((e _).mp t).1,?_⟩
    intro r s l n q u w
    have m := P.full.down P.full.carrier_mem q.property
    rcases d _ (h l) _ (h n) with k|k
    · exact Subtype.ext ((probe_order_read k).resolve_right
        (fun z => z.2 rfl ⟨_,m,q.property,u,w⟩)).2
    exact Subtype.ext ((probe_order_read k).resolve_right
      (fun z => z.2 rfl ⟨_,m,q.property,w,u⟩)).2.symm
  · exact fun _ t => (rel_mem.mp (sub (h t))).2.2.1
  exact fun _ t _ u => (d _ (h t) _ (h u)).imp (probe_top B) (probe_top B)

end IU1634.Internal
