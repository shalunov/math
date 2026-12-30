import RelaySeedFactorAlgebraNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

structure ExactSeedQuotient (M : ZFCModel.{0}) (D F A H T q : M.obj) : Prop where
  stock : ∀ f, M.mem f H ↔ M.Map f D A
  map : M.Map q H T
  onto : M.Onto q H T
  atomic : ∀ f g c, M.mem f H → M.mem g H →
    (testAt M c (M.app q f) (M.app q g) ↔ modSeed M D F f g c)

theorem actual_seed_atomic_test {D A f g : M.obj} (fm : M.Map f D A) (gm : M.Map g D A) (c : Bool) :
    ∃ C, SeedTest M D C (fun d => testAt M c (M.app f d) (M.app g d)) := by
  obtain ⟨C,r⟩ := M.cut D (push f (M.env g))
    (fun q => ∃ a b, M.atPair (q 1) (q 0) a ∧ M.atPair (q 2) (q 0) b ∧ testAt M c a b)
    (by cases c <;> unfold testAt <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> sets16410)
  change ∀ d, M.mem d C ↔ M.mem d D ∧ ∃ a b, M.atPair f d a ∧ M.atPair g d b ∧ testAt M c a b at r
  exact ⟨C,fun d => (r _).trans (and_congr_right fun dd =>
    ⟨fun ⟨a,b,da,db,ab⟩ => by rwa [← map_at fm da,← map_at gm db] at ab,
      fun ab => ⟨_,_,(fm.2 _ dd).2,(gm.2 _ dd).2,ab⟩⟩)⟩

theorem intrinsic_seed_factor_atomic {D D' F F' A H H' T T' q q' p f g a b : M.obj}
    (I : ExactSeedQuotient M D F A H T q) (I' : ExactSeedQuotient M D' F' A H' T' q')
    (pm : M.Map p D' D) (pull : SeedPullMeasure M D D' F F' p)
    (fh : M.mem f H) (gh : M.mem g H) (ah : M.mem a H') (bh : M.mem b H')
    (fa : SeedPullFunc M p f a) (gb : SeedPullFunc M p g b) (c : Bool) :
    testAt M c (M.app q f) (M.app q g) ↔ testAt M c (M.app q' a) (M.app q' b) := by
  have fm := (I.stock _).mp fh
  have gm := (I.stock _).mp gh
  have am := (I'.stock _).mp ah
  have bm := (I'.stock _).mp bh
  obtain ⟨B,t⟩ := actual_seed_atomic_test fm gm c
  refine (I.atomic _ _ _ fh gh).trans ((intrinsic_seed_acceptance_pull pm pull t).trans ?_)
  exact (seed_accepted_congr (fun d dd => by
    rw [seed_pull_function_read pm fm am fa dd,seed_pull_function_read pm gm bm gb dd])).trans
      (I'.atomic _ _ _ ah bh).symm

theorem intrinsic_seed_factor_map {D D' F F' A H H' T T' q q' p : M.obj}
    (I : ExactSeedQuotient M D F A H T q) (I' : ExactSeedQuotient M D' F' A H' T' q')
    (pm : M.Map p D' D) (pull : SeedPullMeasure M D D' F F' p) :
    ∃ k, M.Map k T T' ∧ M.InjOn k T ∧
      ∀ f g, M.mem f H → M.mem g H' → SeedPullFunc M p f g →
        M.app k (M.app q f) = M.app q' g := by
  obtain ⟨k,r⟩ := M.relate T T' (push H (push H' (push p (push q (M.env q')))))
    (fun s => ∃ f g, M.mem f (s 2) ∧ M.mem g (s 3) ∧ SeedPullFunc M (s 4) f g ∧
      M.atPair (s 5) f (s 0) ∧ M.atPair (s 6) g (s 1)) (by unfold SeedPullFunc; sets16410)
  change M.Rel T T' k (fun x y => ∃ f g, M.mem f H ∧ M.mem g H' ∧ SeedPullFunc M p f g ∧
    M.atPair q f x ∧ M.atPair q' g y) at r
  have compare {f g a b : M.obj} (fh : M.mem f H) (gh : M.mem g H)
      (ah : M.mem a H') (bh : M.mem b H') (fa : SeedPullFunc M p f a) (gb : SeedPullFunc M p g b) :
      M.app q f = M.app q g ↔ M.app q' a = M.app q' b :=
    intrinsic_seed_factor_atomic I I' pm pull fh gh ah bh fa gb true
  obtain ⟨km,kr⟩ := r.map (by
    intro t tt
    obtain ⟨f,fh,ft⟩ := I.onto _ tt
    obtain ⟨g,gm,fg⟩ := actual_seed_pull_function pm ((I.stock _).mp fh)
    have gh := (I'.stock _).mpr gm
    refine ⟨_,(I'.map.2 _ gh).1,⟨f,g,fh,gh,fg,ft ▸ (I.map.2 _ fh).2,(I'.map.2 _ gh).2⟩,?_⟩
    rintro z _ ⟨a,b,ah,bh,ab,at',bz⟩
    exact (map_at I'.map bz).symm.trans
      ((compare ah fh bh gh ab fg).mp ((map_at I.map at').trans ft.symm)))
  have read f g (fh : M.mem f H) (gh : M.mem g H') (rg : SeedPullFunc M p f g) :
      M.app k (M.app q f) = M.app q' g :=
    map_at km ((r.2 _ _ (I.map.2 _ fh).1 (I'.map.2 _ gh).1).mpr
      ⟨f,g,fh,gh,rg,(I.map.2 _ fh).2,(I'.map.2 _ gh).2⟩)
  refine ⟨k,km,?_,read⟩
  intro u v uu vv uv
  obtain ⟨f,fh,rfl⟩ := I.onto _ uu
  obtain ⟨g,gh,rfl⟩ := I.onto _ vv
  obtain ⟨a,am,fa⟩ := actual_seed_pull_function pm ((I.stock _).mp fh)
  obtain ⟨b,bm,gb⟩ := actual_seed_pull_function pm ((I.stock _).mp gh)
  have ah := (I'.stock _).mpr am
  have bh := (I'.stock _).mpr bm
  rw [read _ _ fh ah fa,read _ _ gh bh gb] at uv
  exact (compare fh gh ah bh fa gb).mpr uv

end IU13B2.Dyadic.InternalTree.Loom
