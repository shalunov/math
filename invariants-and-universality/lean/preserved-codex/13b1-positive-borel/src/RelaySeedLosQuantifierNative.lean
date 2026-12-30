import RelaySeedIntrinsicTransitiveNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

def SeedAccepted (M : ZFCModel.{0}) (D F : M.obj) (P : M.obj → Prop) :=
  ∃ C, M.mem C F ∧ ∀ i, M.mem i C ↔ M.mem i D ∧ P i

/-- Exact existential Łoś step for an arbitrary internally coded test
relation. The witness is a genuine model map from the entire seed domain,
including coordinates outside the accepted test. -/
theorem intrinsic_seed_exists_iff {D F A R : M.obj} {P : M.obj → M.obj → Prop}
    (uf : SeedFilter M D F) (a0 : ∃ a, M.mem a A) (r : M.Rel D A R P) :
    SeedAccepted M D F (fun i => ∃ a, M.mem a A ∧ P i a) ↔
      ∃ h, M.Map h D A ∧ SeedAccepted M D F (fun i => P i (M.app h i)) := by
  obtain ⟨C,c⟩ := M.cut D (push A (M.env R))
    (fun q => ∃ a, M.mem a (q 1) ∧ M.atPair (q 2) (q 0) a) (by sets16410)
  change ∀ i, M.mem i C ↔ M.mem i D ∧ ∃ a, M.mem a A ∧ M.atPair R i a at c
  have cc i : M.mem i C ↔ M.mem i D ∧ ∃ a, M.mem a A ∧ P i a := by
    refine (c _).trans (and_congr_right fun id => ?_)
    exact ⟨fun ⟨a,aa,ia⟩ => ⟨a,aa,(r.2 _ _ id aa).mp ia⟩,
      fun ⟨a,aa,p⟩ => ⟨a,aa,(r.2 _ _ id aa).mpr p⟩⟩
  constructor
  · rintro ⟨B,bf,bb⟩
    have cb : C = B := M.laws.ext _ _ (fun i => (cc i).trans (bb i).symm)
    have cf := cb.symm ▸ bf
    obtain ⟨R',rr⟩ := M.relate D A (push C (M.env R))
      (fun q => M.mem (q 0) (q 2) → M.atPair (q 3) (q 0) (q 1)) (by sets16410)
    change M.Rel D A R' (fun i a => M.mem i C → M.atPair R i a) at rr
    obtain ⟨h,hm,hr⟩ := select rr (by
      intro i id
      by_cases ic : M.mem i C
      · obtain ⟨_,a,aa,ia⟩ := (c _).mp ic
        exact ⟨a,aa,fun _ => ia⟩
      · obtain ⟨a,aa⟩ := a0
        exact ⟨a,aa,fun q => (ic q).elim⟩)
    obtain ⟨T,t⟩ := M.cut D (push h (M.env R))
      (fun q => ∃ a, M.atPair (q 1) (q 0) a ∧ M.atPair (q 2) (q 0) a) (by sets16410)
    change ∀ i, M.mem i T ↔ M.mem i D ∧ ∃ a, M.atPair h i a ∧ M.atPair R i a at t
    have tt i : M.mem i T ↔ M.mem i D ∧ P i (M.app h i) := by
      refine (t _).trans (and_congr_right fun id => ?_)
      constructor
      · rintro ⟨a,ha,ra⟩
        rw [← map_at hm ha] at ra
        exact (r.2 _ _ id (hm.2 _ id).1).mp ra
      · intro a
        exact ⟨_,(hm.2 _ id).2,(r.2 _ _ id (hm.2 _ id).1).mpr a⟩
    have cT : M.sub C T := by
      intro i ic
      have id := ((cc _).mp ic).1
      exact (t _).mpr ⟨id,_,(hm.2 _ id).2,hr _ id ic⟩
    exact ⟨h,hm,T,uf.up _ _ cf cT (fun i j => ((tt i).mp j).1),tt⟩
  · rintro ⟨h,hm,T,tf,tt⟩
    refine ⟨C,uf.up _ _ tf ?_ (fun i h => ((cc i).mp h).1),cc⟩
    intro i it
    obtain ⟨id,hit⟩ := (tt _).mp it
    exact (cc _).mpr ⟨id,_,(hm.2 _ id).1,hit⟩

end IU13B2.Dyadic.InternalTree.Loom
