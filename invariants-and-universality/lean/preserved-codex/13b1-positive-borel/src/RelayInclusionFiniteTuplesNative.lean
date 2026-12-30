import StemLift
import IU13B1Elementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V M : ZFCModel.{0}}

/-- Adjoining one old point stays inside the image of the old power set. -/
private theorem tuple_adjoin_old (e : Inclusion V M) {C : V.obj} {u z : M.obj}
    (hu : M.mem u (e.j (V.power C))) (hz : M.mem z (e.j C)) :
    M.mem (M.adjoin u z) (e.j (V.power C)) := by
  obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hu
  obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp hz
  have old : V.mem (V.adjoin a b) (V.power C) := by
    apply (V.laws.power_spec _ _).mpr
    intro y hy
    exact ((V.adjoin_iff _ _ _).mp hy).elim ((V.laws.power_spec _ _).mp ha y)
      (fun eq => eq.symm ▸ hb)
  refine (e.members _ _).mpr ⟨_,old,?_⟩
  apply M.laws.ext
  intro t
  rw [e.members,M.adjoin_iff]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ((V.adjoin_iff _ _ _).mp hy).imp (e.mem _ _).mpr (congrArg e.j)
  · rintro (h|rfl)
    · obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp h
      exact ⟨y,(V.adjoin_iff _ _ _).mpr (.inl hy),rfl⟩
    · exact ⟨b,(V.adjoin_iff _ _ _).mpr (.inr rfl),rfl⟩

private def TupleInitialGraph (M : ZFCModel.{0}) (s k u : M.obj) :=
  ∀ z, M.mem z u ↔ ∃ i y, M.mem i k ∧ M.atPair s i y ∧ z = M.ordered i y

/-- Perform induction in the receiving model, with the image of the old
power set as a parameter. No external finiteness of n is required. -/
private theorem tuple_graph_old (e : Inclusion V M) {n X C : V.obj} {s : M.obj}
    (nw : V.mem n V.omega) (prod : V.Product n X C) (sm : M.Map s (e.j n) (e.j X)) :
    M.mem s (e.j (V.power C)) := by
  have nat : M.mem (e.j n) M.omega := e.natural ▸ (e.mem _ _).mpr nw
  have build : ∀ k, M.mem k M.omega → M.sub k (e.j n) →
      ∃ u, M.mem u (e.j (V.power C)) ∧ TupleInitialGraph M s k u := by
    refine M.induct (push (e.j n) (push (e.j (V.power C)) (M.env s)))
      (fun q => M.sub (q 0) (q 1) →
        ∃ u, M.mem u (q 2) ∧ TupleInitialGraph M (q 3) (q 0) u)
      (by unfold TupleInitialGraph; sets16410) ?_ ?_
    · intro _
      have base : M.mem M.empty (e.j (V.power C)) := by
        rw [← e.zero]
        exact (e.mem _ _).mpr ((V.laws.power_spec _ _).mpr
          (fun _ h => (V.laws.empty_spec _ h).elim))
      refine ⟨M.empty,base,?_⟩
      change TupleInitialGraph M s M.empty M.empty
      intro z
      exact ⟨fun h => (M.laws.empty_spec _ h).elim,
        fun ⟨_,_,h,_,_⟩ => (M.laws.empty_spec _ h).elim⟩
    · intro k _ ih sub
      change M.sub (M.succ k) (e.j n) at sub
      change M.sub k (e.j n) → ∃ u, M.mem u (e.j (V.power C)) ∧ TupleInitialGraph M s k u at ih
      obtain ⟨u,hu,read⟩ := ih (fun _ h => sub _ ((M.mem_succ _ _).mpr (.inl h)))
      have kn := sub _ ((M.mem_succ _ _).mpr (.inr rfl))
      have val := sm.2 _ kn
      have point : M.mem (M.ordered k (M.app s k)) (e.j C) :=
        (lift_product e prod _).mpr ⟨k,_,kn,val.1,rfl⟩
      refine ⟨_,tuple_adjoin_old e hu point,?_⟩
      change TupleInitialGraph M s (M.succ k) (M.adjoin u (M.ordered k (M.app s k)))
      intro z
      rw [M.adjoin_iff,read z]
      constructor
      · rintro (⟨i,y,ik,iy,eq⟩|eq)
        · exact ⟨i,y,(M.mem_succ _ _).mpr (.inl ik),iy,eq⟩
        · exact ⟨k,_,(M.mem_succ _ _).mpr (.inr rfl),val.2,eq⟩
      · rintro ⟨i,y,ik,iy,eq⟩
        rcases (M.mem_succ _ _).mp ik with lt|same
        · exact .inl ⟨i,y,lt,iy,eq⟩
        · subst i
          exact .inr (eq.trans (congrArg (M.ordered k) (map_at sm iy).symm))
  obtain ⟨u,hu,read⟩ := build _ nat (fun _ h => h)
  have eq : u = s := by
    apply M.laws.ext
    intro z
    rw [read z]
    constructor
    · rintro ⟨i,y,_,iy,rfl⟩
      exact iy
    · intro h
      obtain ⟨i,hi,rfl⟩ := sm.1 _ h
      exact ⟨i,_,hi,(sm.2 _ hi).2,rfl⟩
  exact eq ▸ hu

/-- The old tuple stock is exactly the receiving model's tuple stock at
every arity in the original model's omega. -/
theorem actual_inclusion_codes {n X U : V.obj} (e : Inclusion V M)
    (nw : V.mem n V.omega) (cu : codes V n X U) :
    codes M (e.j n) (e.j X) (e.j U) := by
  intro s
  constructor
  · intro hs
    obtain ⟨t,ht,rfl⟩ := (e.members _ _).mp hs
    exact lift_map e ((cu _).mp ht)
  · intro sm
    obtain ⟨C,prod⟩ := V.cartesian n X
    obtain ⟨t,ht,rfl⟩ := (e.members _ _).mp (tuple_graph_old e nw prod sm)
    have tc := (V.laws.power_spec _ _).mp ht
    have rel : V.Rel n X t (V.atPair t) :=
      ⟨fun z hz => (prod _).mp (tc _ hz),fun _ _ _ _ => Iff.rfl⟩
    apply (e.mem _ _).mpr
    apply (cu _).mpr
    refine (rel.map ?_).1
    intro i hi
    have val := sm.2 _ ((e.mem _ _).mpr hi)
    obtain ⟨x,hx,eq⟩ := (e.members _ _).mp val.1
    have ix : M.atPair (e.j t) (e.j i) (e.j x) := eq.symm ▸ val.2
    refine ⟨x,hx,(e.graph _ _ _).mp ix,?_⟩
    intro y _ iy
    exact e.inj _ _ ((map_at sm ((e.graph _ _ _).mpr iy)).symm.trans eq.symm)

end IU13B2.Dyadic.InternalTree.Loom
