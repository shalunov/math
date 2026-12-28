import IU13BNativeRankClockSlots

set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.RankClock.Native
open IU16410 IU16410.ZFCModel IU13B1.RankClock IU13B1.Projection IU13B1.Towers

variable {M : ZFCModel.{0}} {I R N Y g X : M.obj}

/-- Simultaneous internally coded lookup tables for the original stage
rows. Each output table is bounded by the one actual \(\omega\times\omega\)
carrier, not an externally indexed collection of choices. -/
theorem actual_clock_slot_family (gm : M.Map g M.omega X)
    (rows : M.Map R I Y) (lengths : M.Map N I M.omega)
    (rising : ∀ i, M.mem i I → Rising M (M.app R i) (M.succ (M.app N i)) X)
    (layout : ∀ i, M.mem i I → Layout M M.empty (M.app R i) (M.app N i) g) :
    ∃ C F, M.Product M.omega M.omega C ∧ M.Map F I (M.power C) ∧
      (∀ i, M.mem i I → SlotMap M (M.app R i) (M.app N i) g (M.app F i) ∧
        Change M (M.app R i) (M.app F i) g) ∧
      ∀ i j k, M.mem i I → M.mem j I → M.mem k (M.app N i) → M.mem k (M.app N j) →
        M.app (M.app R i) (M.app (M.app F i) k) = M.app (M.app R j) (M.app (M.app F j) k) := by
  obtain ⟨C,cp⟩ := M.cartesian M.omega M.omega
  obtain ⟨_,rel⟩ := M.relate I (M.power C)
    (push R (push N (push g (push M.omega (M.env M.empty)))))
    (fun u => ∃ r n, M.atPair (u 2) (u 0) r ∧ M.atPair (u 3) (u 0) n ∧
      M.Map (u 1) n (u 5) ∧ ∀ k j, M.mem k n →
        (M.atPair (u 1) k j ↔ M.mem (u 6) j ∧
          ∃ x, M.atPair r j x ∧ M.atPair (u 4) k x)) (by sets16410)
  change M.Rel I (M.power C) _ (fun i f => ∃ r n,
    M.atPair R i r ∧ M.atPair N i n ∧ M.Map f n M.omega ∧
    ∀ k j, M.mem k n → (M.atPair f k j ↔ M.mem M.empty j ∧
      ∃ x, M.atPair r j x ∧ M.atPair g k x)) at rel
  obtain ⟨F,fm,Corr⟩ := select rel (fun i hi => by
    have n := lengths.2 _ hi
    have ns := M.omega_ord.1 _ n.1
    have ss := M.omega_ord.1 _ (M.laws.infinity.1.2 _ n.1)
    obtain ⟨f,fs,_⟩ := actual_slot_map n.1 gm (rising i hi) (layout i hi)
    have fi : M.mem f (M.power C) := (M.laws.power_spec _ _).mpr (by
      intro p hp
      obtain ⟨k,hk,e⟩ := fs.1.1 _ hp
      exact (cp _).mpr ⟨k,_,ns _ hk,ss _ (fs.1.2 _ hk).1,e⟩)
    refine ⟨f,fi,_,_,(rows.2 _ hi).2,n.2,⟨fs.1.1,fun k hk => ⟨ss _ (fs.1.2 _ hk).1,
      (fs.1.2 _ hk).2⟩⟩,fun k j hk => ?_⟩
    have dom := ns _ hk
    constructor
    · intro eq
      obtain ⟨p,s⟩ := (fs.2 k j hk).mp eq
      exact ⟨p,_,s,(gm.2 _ dom).2⟩
    · rintro ⟨p,x,s,gx⟩
      exact (fs.2 k j hk).mpr ⟨p,map_at gm gx ▸ s⟩)
  have result (i : M.obj) (hi : M.mem i I) :
      SlotMap M (M.app R i) (M.app N i) g (M.app F i) ∧
        Change M (M.app R i) (M.app F i) g := by
    obtain ⟨r,n,ri,ni,mm,ex⟩ := Corr _ hi
    rw [←map_at lengths ni] at mm ex
    rw [←map_at rows ri] at ex
    have row := rising i hi
    have lookup (k j : M.obj) (hk : M.mem k (M.app N i)) :
        M.atPair (M.app F i) k j ↔ M.mem M.empty j ∧ M.atPair (M.app R i) j (M.app g k) := by
      have ko := M.omega_ord.1 _ (lengths.2 _ hi).1 _ hk
      constructor
      · intro p
        obtain ⟨pos,x,rx,gx⟩ := (ex _ _ hk).mp p
        exact ⟨pos,map_at gm gx ▸ rx⟩
      · rintro ⟨pos,rx⟩
        exact (ex _ _ hk).mpr ⟨pos,_,rx,(gm.2 _ ko).2⟩
    refine ⟨⟨⟨mm.1,fun k hk => ?_⟩,lookup⟩,?_⟩
    · have p := (mm.2 _ hk).2
      exact ⟨(pair_domain row.1 ((lookup _ _ hk).mp p).2).1,p⟩
    · intro k j p
      have hk := (pair_domain mm p).1
      have ko := M.omega_ord.1 _ (lengths.2 _ hi).1 _ hk
      exact ⟨_,((lookup _ _ hk).mp p).2,(gm.2 _ ko).2⟩
  exact ⟨C,F,cp,fm,result,fun i j k hi hj ki kj =>
    (result i hi).1.recurrence (result j hj).1 (rising i hi) (rising j hj) ki kj⟩

end IU13B1.RankClock.Native
