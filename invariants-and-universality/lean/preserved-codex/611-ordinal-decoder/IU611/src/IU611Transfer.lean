import IU611Inclusion

/-! Upward transfer of an internal assignment of well-orders between
transitive models sharing all subsets of ω. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} [zn : ZF N] [zm : ZF M]
namespace Inclusion
variable (j : Inclusion N M) {a b f x y t r s : N.obj}

theorem succ : j.up (N.succ a) = M.succ (j.up a) := by
  apply zm.ext
  intro u
  rw [j.members,succMem,j.members]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases succMem.mp ht with k|rfl
    · exact .inl ⟨t,k,rfl⟩
    exact .inr rfl
  rintro (⟨t,ht,rfl⟩|rfl)
  · exact ⟨_,succMem.mpr (.inl ht),rfl⟩
  exact ⟨_,succMem.mpr (.inr rfl),rfl⟩

omit zn zm in
theorem ordinal (ha : N.Ordinal a) : M.Ordinal (j.up a) := by
  refine ⟨j.trans.mpr ha.1,?_,?_⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
    exact j.trans.mpr (ha.2.1 _ hi)
  intro u v hu hv
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
  obtain ⟨k,hk,rfl⟩ := (j.members _ _).mp hv
  exact (ha.2.2 _ _ hi hk).imp (congrArg j.up) (Or.imp j.mem.mpr j.mem.mpr)

theorem inductiveIff : M.inductiveSet (j.up a) ↔ N.inductiveSet a := by
  rw [Sets.inductiveSet,Sets.inductiveSet,←j.empty,j.mem]
  apply and_congr Iff.rfl
  constructor
  · intro h i hi
    rw [←j.mem,j.succ]
    exact h _ (j.mem.mpr hi)
  intro h u hu
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
  rw [←j.succ,j.mem]
  exact h i hi

theorem omega : j.up N.omega = M.omega := by
  have sub := zm.infinity.2 _ (j.inductiveIff.mpr zn.infinity.1)
  rcases ordinalSub (omegaTrans M) (j.ordinal (omegaOrdinal N)) sub with e|h
  · exact e.symm
  obtain ⟨t,ht,e⟩ := (j.members _ _).mp h
  have k : N.inductiveSet t := j.inductiveIff.mp (by rw [e];exact zm.infinity.1)
  exact (irreflexive _ (zn.infinity.2 t k t ht)).elim

omit zn in
theorem tcUp (full : j.Full t) (k : TC N a t) : TC M (j.up a) (j.up t) := by
  refine ⟨j.mem.mpr k.1,j.trans.mpr k.2.1,?_⟩
  intro u hu h
  obtain ⟨v,hv⟩ := zm.separation (.mem 0 1) (env u) (j.up t)
  have spec (x) : M.mem x v ↔ M.mem x (j.up t) ∧ M.mem x u := hv x
  have tr : M.isTrans v := by
    intro i hi l hl
    obtain ⟨ht,hu'⟩ := (spec _).mp hi
    exact (spec _).mpr ⟨(j.trans.mpr k.2.1) _ ht _ hl,h _ hu' _ hl⟩
  obtain ⟨b,hb⟩ := full v (fun i hi => ((spec i).mp hi).1)
  have hab : N.mem a b := by rw [←j.mem,hb,spec];exact ⟨j.mem.mpr k.1,hu⟩
  have hbb : N.isTrans b := j.trans.mp (by rw [hb];exact tr)
  have sub := j.sub.mpr (k.2.2 b hab hbb)
  rw [hb] at sub
  exact fun i hi => ((spec _).mp (sub _ hi)).2

theorem woUp (full : j.Full t) (k : WellOrder N r t) :
    WellOrder M (j.up r) (j.up t) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := (j.members _ _).mp hv
    obtain ⟨i,l,hi,hl,rfl⟩ := k.1 u hu
    exact ⟨_,_,j.mem.mpr hi,j.mem.mpr hl,j.ordered⟩
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
    exact fun h => k.2.1 _ hi (j.edge.mp h)
  · intro u v w hu hv hw
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
    obtain ⟨l,hl,rfl⟩ := (j.members _ _).mp hv
    obtain ⟨m,hm,rfl⟩ := (j.members _ _).mp hw
    rw [j.edge,j.edge,j.edge]
    exact k.2.2.1 _ _ _ hi hl hm
  · intro u v hu hv
    obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hu
    obtain ⟨l,hl,rfl⟩ := (j.members _ _).mp hv
    exact (k.2.2.2.1 _ _ hi hl).imp (congrArg j.up) (Or.imp j.edge.mpr j.edge.mpr)
  intro u sub ne
  obtain ⟨b,rfl⟩ := full u sub
  obtain ⟨i,hi,m⟩ := k.2.2.2.2 b (j.sub.mp sub)
    (fun e => ne ((congrArg j.up e).trans j.empty))
  refine ⟨_,j.mem.mpr hi,?_⟩
  intro v hv
  obtain ⟨l,hl,rfl⟩ := (j.members _ _).mp hv
  exact fun h => m l hl (j.edge.mp h)

theorem subHCUp (full : j.Full N.omega) (h : SubHC N s) : SubHC M (j.up s) := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := (j.members _ _).mp hu
  obtain ⟨t,ht,ct⟩ := h _ ha
  exact ⟨_,j.tcUp (j.fullOfInjection full ct) ht,j.omega ▸ j.atMostUp ct⟩

theorem simultaneousUp (full : j.Full N.omega) (h : SubHC N s) (hs : Simultaneous N s) :
    Simultaneous M (j.up s) := by
  obtain ⟨g,hg,assn⟩ := hs
  refine ⟨_,j.graphUp hg,?_⟩
  intro u hu
  obtain ⟨a,ha,rfl⟩ := (j.members _ _).mp hu
  obtain ⟨t,ht,ct⟩ := h _ ha
  obtain ⟨v,hv,r⟩ := assn a ha
  have e := tcUnique ht hv
  subst v
  have ft := j.fullOfInjection full ct
  rw [j.evaluate hg ha]
  exact ⟨_,j.tcUp ft ht,j.woUp ft r⟩

end Inclusion
end IU611
