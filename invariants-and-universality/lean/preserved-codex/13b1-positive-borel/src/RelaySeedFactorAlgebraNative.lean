import RelaySeedFactorTransportNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_closed_relation_swap {n A T X Y G : M.obj}
    (cg : Closed M n A T X Y G) :
    ∃ G', Closed M n T A Y X G' ∧ ∀ a b, M.atPair G' b a ↔ M.atPair G a b := by
  let V := M.sUnion (M.sUnion G)
  obtain ⟨R,rr⟩ := M.relate V V (M.env G) (fun q => M.atPair (q 2) (q 1) (q 0)) (by sets16410)
  change M.Rel V V R (fun b a => M.atPair G a b) at rr
  have rev a b : M.atPair R b a ↔ M.atPair G a b := by
    constructor
    · intro h
      obtain ⟨x,y,xv,yv,e⟩ := rr.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact (rr.2 _ _ xv yv).mp h
    · intro h
      have d₁ : M.mem (M.pair a b) (M.sUnion G) :=
        (M.laws.union_spec _ _).mpr ⟨_,h,(M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
      have av : M.mem a V := (M.laws.union_spec _ _).mpr ⟨_,d₁,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      have bv : M.mem b V := (M.laws.union_spec _ _).mpr ⟨_,d₁,(M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
      exact (rr.2 _ _ bv av).mpr h
  refine ⟨R,⟨?_,?_,?_,?_⟩,rev⟩
  · intro i j ii jj b a ab
    exact (rev _ _).mpr (cg.atoms _ _ ii jj _ _ (ab.elim
      (fun h => .inl ⟨h.2,h.1⟩) (fun h => .inr ⟨h.2,h.1⟩)))
  · intro b a ba d c db ca
    exact (rev _ _).mpr (cg.neg _ _ ((rev _ _).mp ba) _ _ ca db)
  · intro b a d c ba dc f e fa fb
    exact (rev _ _).mpr (cg.conj _ _ _ _ ((rev _ _).mp ba) ((rev _ _).mp dc) _ _ fb fa)
  · intro i ii b a ba d c db ca
    exact (rev _ _).mpr (cg.some _ ii _ _ ((rev _ _).mp ba) _ _ ca db)

end IU13B2.Dyadic.InternalTree.Loom
