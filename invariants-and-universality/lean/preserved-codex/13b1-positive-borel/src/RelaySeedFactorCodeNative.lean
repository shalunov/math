import RelayShortDerivedFactorTransitionNative

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

def SeedFactorCode (M : ZFCModel.{0}) (P q q' k : M.obj) :=
  ∀ x y, M.atPair k x y ↔
    ∃ f g, M.atPair q f x ∧ M.atPair q' g y ∧ SeedPullFunc M P f g

theorem seed_factor_code_definable (a b c d : Nat) :
    M.D (fun q => SeedFactorCode M (q a) (q b) (q c) (q d)) := by
  unfold SeedFactorCode SeedPullFunc
  sets16410

theorem seed_factor_code_unique {P q q' k k' : M.obj}
    (a : SeedFactorCode M P q q' k) (b : SeedFactorCode M P q q' k')
    {T S : M.obj} (km : M.Map k T S) (km' : M.Map k' T S) : k = k' := by
  apply M.laws.ext
  intro r
  constructor
  · intro rr
    obtain ⟨x,y,_,_,rfl⟩ := km.1 _ rr
    exact (b _ _).mpr ((a _ _).mp rr)
  · intro rr
    obtain ⟨x,y,_,_,rfl⟩ := km'.1 _ rr
    exact (a _ _).mpr ((b _ _).mp rr)

theorem seed_factor_code_iff {U V F F' A H H' T T' q q' P k : M.obj}
    (I : ExactSeedQuotient M U F A H T q) (J : ExactSeedQuotient M V F' A H' T' q')
    (pm : M.Map P V U) (km : M.Map k T T') :
    SeedFactorCode M P q q' k ↔
      ∀ f g, M.mem f H → M.mem g H' → SeedPullFunc M P f g →
        M.app k (M.app q f) = M.app q' g := by
  constructor
  · intro code f g fh gh p
    exact map_at km ((code _ _).mpr ⟨f,g,(I.map.2 _ fh).2,(J.map.2 _ gh).2,p⟩)
  · intro read x y
    constructor
    · intro h
      have xt := (pair_domain km h).1
      obtain ⟨f,fh,fx⟩ := I.onto _ xt
      obtain ⟨g,gm,p⟩ := actual_seed_pull_function pm ((I.stock _).mp fh)
      have gh := (J.stock _).mpr gm
      have gy : M.app q' g = y := (read _ _ fh gh p).symm.trans ((congrArg (M.app k) fx).trans (map_at km h))
      exact ⟨f,g,fx ▸ (I.map.2 _ fh).2,gy ▸ (J.map.2 _ gh).2,p⟩
    · rintro ⟨f,g,fx,gy,p⟩
      rw [← map_at I.map fx, ← map_at J.map gy, ← read _ _ (pair_domain I.map fx).1 (pair_domain J.map gy).1 p]
      exact (km.2 _ (I.map.2 _ (pair_domain I.map fx).1).1).2

end IU13B2.Dyadic.InternalTree.Loom.RankSets
