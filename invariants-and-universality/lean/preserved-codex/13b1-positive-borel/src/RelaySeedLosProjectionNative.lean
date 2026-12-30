import RelaySeedLosAssignmentsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

def SeedLosPair (M : ZFCModel.{0}) (n D F _A T H X q a b : M.obj) :=
  ∀ s W t, M.Map s n H → M.Map W D X → M.Map t n T →
    (∀ i, M.mem i n → M.app t i = M.app q (M.app s i)) →
    (∀ d, M.mem d D → SeedTupleRead M s d (M.app W d)) →
    (M.mem t b ↔ SeedAccepted M D F (fun d => M.mem (M.app W d) a))

def SeedColumn (M : ZFCModel.{0}) (n A u v i : M.obj) :=
  LevyGraph M u n A ∧ LevyGraph M v n A ∧
    ∀ k x y, M.mem k n → k ≠ i → M.atPair u k x → M.atPair v k y → x = y

theorem seed_column_iff {n A u v i : M.obj} :
    SeedColumn M n A u v i ↔ column M n A u v i := by
  constructor
  · rintro ⟨u',v',ok⟩
    exact ⟨u'.map,v'.map,fun k kn ki => ok _ _ _ kn ki (u'.map.2 _ kn).2 (v'.map.2 _ kn).2⟩
  · rintro ⟨u',v',ok⟩
    refine ⟨LevyGraph.of_map u',LevyGraph.of_map v',?_⟩
    intro k x y kn ki ux vy
    exact (map_at u' ux).symm.trans ((ok _ kn ki).trans (map_at v' vy))

theorem seed_accepted_congr {D F : M.obj} {P Q : M.obj → Prop}
    (h : ∀ d, M.mem d D → (P d ↔ Q d)) :
    SeedAccepted M D F P ↔ SeedAccepted M D F Q := by
  constructor
  · rintro ⟨C,cf,c⟩
    exact ⟨C,cf,fun x => (c _).trans (and_congr_right (h x))⟩
  · rintro ⟨C,cf,c⟩
    exact ⟨C,cf,fun x => (c _).trans (and_congr_right fun hx => (h x hx).symm)⟩

theorem intrinsic_seed_los_projection {n D F A T H X q a b a' b' i : M.obj}
    (uf : SeedFilter M D F) (a0 : ∃ a, M.mem a A)
    (stock : ∀ f, M.mem f H ↔ M.Map f D A)
    (code : codes M n A X) (qm : M.Map q H T) (qo : M.Onto q H T)
    (ii : M.mem i n) (la : IU13B1.Large.project M n A a i a') (lb : IU13B1.Large.project M n T b i b')
    (los : SeedLosPair M n D F A T H X q a b) :
    SeedLosPair M n D F A T H X q a' b' := by
  intro s W t sm wm tm matcht wt
  have replaceS h (hh : M.mem h H) :
      ∃ s' W', M.Map s' n H ∧ M.app s' i = h ∧ (∀ j, M.mem j n → j ≠ i → M.app s' j = M.app s j) ∧
        M.Map W' D X ∧ (∀ d, M.mem d D → SeedTupleRead M s' d (M.app W' d)) ∧
        ∀ d, M.mem d D → M.app (M.app W' d) i = M.app h d ∧ column M n A (M.app W d) (M.app W' d) i := by
    obtain ⟨s',sm',si,same⟩ := actual_replace_model_coordinate sm ii hh
    obtain ⟨W',wm',wt'⟩ := intrinsic_seed_transpose_tuple sm' (fun f h => (stock f).mp h) code
    refine ⟨s',W',sm',si,same,wm',wt',?_⟩
    intro d dd
    exact seed_tuple_replacement_matches sm sm' (fun f h => (stock f).mp h)
      ((code _).mp (wm.2 _ dd).1) ((code _).mp (wm'.2 _ dd).1) (wt _ dd) (wt' _ dd) dd ii si same
  constructor
  · intro pt
    obtain ⟨t',bt',colt⟩ := (lb _).mp pt
    obtain ⟨h,hh,ht⟩ := qo _ (colt.2.1.2 _ ii).1
    obtain ⟨s',W',sm',si,same,wm',wt',wc⟩ := replaceS _ hh
    have m' j (jj : M.mem j n) : M.app t' j = M.app q (M.app s' j) := by
      by_cases eq : j = i
      · subst j
        rw [si,ht]
      · rw [← colt.2.2 _ jj eq,same _ jj eq,matcht _ jj]
    have pass := (los _ _ _ sm' wm' colt.2.1 m' wt').mp bt'
    obtain ⟨B,bf,bd⟩ := pass
    obtain ⟨C,cc⟩ := M.cut D (push W (M.env a'))
      (fun u => ∃ v, M.atPair (u 1) (u 0) v ∧ M.mem v (u 2)) (by sets16410)
    change ∀ d, M.mem d C ↔ M.mem d D ∧ ∃ v, M.atPair W d v ∧ M.mem v a' at cc
    have test d : M.mem d C ↔ M.mem d D ∧ M.mem (M.app W d) a' := by
      refine (cc _).trans (and_congr_right fun dd => ?_)
      exact ⟨fun ⟨v,dv,va⟩ => (map_at wm dv).symm ▸ va,fun va => ⟨_,(wm.2 _ dd).2,va⟩⟩
    refine ⟨C,uf.up _ _ bf ?_ (fun d dc => ((test _).mp dc).1),test⟩
    intro d db
    obtain ⟨dd,hit⟩ := (bd _).mp db
    exact (test _).mpr ⟨dd,(la _).mpr ⟨_,hit,(wc _ dd).2⟩⟩
  · intro pass
    obtain ⟨R,r⟩ := M.relate D A (push W (push a (push n (push A (M.env i)))))
      (fun q => ∃ u v, M.atPair (q 2) (q 0) u ∧ M.mem v (q 3) ∧
        SeedColumn M (q 4) (q 5) u v (q 6) ∧ M.atPair v (q 6) (q 1))
      (by unfold SeedColumn LevyGraph; sets16410)
    change M.Rel D A R (fun d y => ∃ u v, M.atPair W d u ∧ M.mem v a ∧
      SeedColumn M n A u v i ∧ M.atPair v i y) at r
    have localI d (dd : M.mem d D) :
        M.mem (M.app W d) a' ↔ ∃ x, M.mem x A ∧ ∃ u v, M.atPair W d u ∧
          M.mem v a ∧ SeedColumn M n A u v i ∧ M.atPair v i x := by
      constructor
      · intro h
        obtain ⟨v,va,cc⟩ := (la _).mp h
        have z := cc.2.1.2 _ ii
        exact ⟨_,z.1,_,_,(wm.2 _ dd).2,va,seed_column_iff.mpr cc,z.2⟩
      · rintro ⟨x,_,u,v,du,va,pp,_⟩
        exact (la _).mpr ⟨_,va,(map_at wm du).symm ▸ seed_column_iff.mp pp⟩
    have ex := (seed_accepted_congr localI).mp pass
    obtain ⟨h,hm,ha⟩ := (intrinsic_seed_exists_iff uf a0 r).mp ex
    have hh := (stock _).mpr hm
    obtain ⟨s',W',sm',si,same,wm',wt',wc⟩ := replaceS _ hh
    have yes : SeedAccepted M D F (fun d => M.mem (M.app W' d) a) := by
      have agree d (dd : M.mem d D) :
          (∃ u v, M.atPair W d u ∧ M.mem v a ∧ SeedColumn M n A u v i ∧ M.atPair v i (M.app h d)) ↔
            M.mem (M.app W' d) a := by
        constructor
        · rintro ⟨u,v,du,va,pp,bi⟩
          have p' : column M n A (M.app W d) v i := (map_at wm du).symm ▸ seed_column_iff.mp pp
          have equal := seed_column_equality_from_mark ii p' (wc _ dd).2
            ((map_at p'.2.1 bi).trans (wc _ dd).1.symm)
          exact equal ▸ va
        · intro a
          exact ⟨_,_,(wm.2 _ dd).2,a,seed_column_iff.mpr (wc _ dd).2,
            (wc _ dd).1 ▸ ((wc _ dd).2.2.1.2 _ ii).2⟩
      exact (seed_accepted_congr agree).mp ha
    obtain ⟨t',tm',ti,tt⟩ := actual_replace_model_coordinate tm ii (qm.2 _ hh).1
    have m' j (jj : M.mem j n) : M.app t' j = M.app q (M.app s' j) := by
      by_cases eq : j = i
      · subst j
        rw [ti,si]
      · rw [tt _ jj eq,same _ jj eq,matcht _ jj]
    exact (lb _).mpr ⟨_,(los _ _ _ sm' wm' tm' m' wt').mpr yes,tm,tm',
      fun j jj ne => (tt _ jj ne).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
