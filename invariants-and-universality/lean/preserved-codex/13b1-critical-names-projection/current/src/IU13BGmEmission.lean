import IU13BGmSchedule

/-! Strictly increasing enumeration is exactly the requirement that II
eventually emits again, at every internal time. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {f g a b a' b' : M.obj}

def frequent (M : ZFCModel.{u}) (e : M.obj) :=
  ∀ i, M.mem i M.omega → ∃ j, M.mem j e ∧ M.mem i j

theorem schedule.frequent (he : real M e) (p : schedule M M.omega e f) :
    frequent M e := by
  obtain ⟨T,t⟩ := M.cut M.omega (M.env f)
    (fun s => ∃ z, M.atPair (s 1) (s 0) z ∧ M.mem z (s 0)) (by int16410)
  change ∀ i, M.mem i T ↔ M.mem i M.omega ∧ ∃ z, M.atPair f i z ∧ M.mem z i at t
  have no (i) (hi : M.mem i M.omega) : ¬M.mem (M.app f i) i := by
    intro l
    obtain ⟨k,hk,m⟩ := M.laws.foundation _ (nonempty_set
      ((t _).mpr ⟨hi,_,(p.1.2 _ hi).2,l⟩))
    obtain ⟨z,y,d,u⟩ := (t _).mp hk
    have yn := M.omega_ord.1 _ z _ u
    have r := (p.1.2 _ yn).2
    exact m _ u ((t _).mpr ⟨yn,_,r,(p.2.2 _ _ _ _ r d).mp u⟩)
  intro i hi
  obtain ⟨a,q⟩ := p.1.2 _ hi
  obtain ⟨b,r⟩ := p.1.2 _ (M.laws.infinity.1.2 _ hi)
  have o := M.omega_ord
  have t' := (p.2.2 _ _ _ _ q r).mp ((M.mem_succ _ _).mpr (.inr rfl))
  refine ⟨_,b,?_⟩
  rcases o.2.2 _ _ hi ((M.laws.power_spec _ _).mp he _ a) with h|h|h
  · exact (congrArg (fun k => M.mem k (M.app f (M.succ i))) h).mpr t'
  · exact o.2.1 _ ((M.laws.power_spec _ _).mp he _ b) _ t' _ h
  · exact (no _ hi h).elim

theorem start (a : frequent M e) :
    ∃ f, M.Map f M.omega e ∧
      ∀ i, M.mem i M.omega → M.mem i (M.app f i) ∧
        ∀ j, M.mem j e → M.mem i j → ¬M.mem j (M.app f i) := by
  obtain ⟨R,r⟩ := M.relate M.omega e (M.env e)
    (fun s => M.mem (s 0) (s 1) ∧ ∀ j, M.mem j (s 2) → M.mem (s 0) j → ¬M.mem j (s 1))
    (by int16410)
  change M.Rel M.omega e R
    (fun i k => M.mem i k ∧ ∀ j, M.mem j e → M.mem i j → ¬M.mem j k) at r
  apply select r
  intro i hi
  obtain ⟨T,t⟩ := M.cut e (M.env i) (fun s => M.mem (s 1) (s 0)) (by int16410)
  change ∀ j, M.mem j T ↔ M.mem j e ∧ M.mem i j at t
  obtain ⟨j,hj,v⟩ := a _ hi
  obtain ⟨k,hk,min⟩ := M.laws.foundation _ (nonempty_set ((t _).mpr ⟨hj,v⟩))
  obtain ⟨u,w⟩ := (t _).mp hk
  exact ⟨k,u,w,fun z hz p q => min _ q ((t _).mpr ⟨hz,p⟩)⟩

theorem schedule_of_frequent (he : real M e) (a : frequent M e) :
    ∃ f, schedule M M.omega e f := by
  have sub := (M.laws.power_spec _ _).mp he
  obtain ⟨_,p,_⟩ := a _ M.laws.infinity.1.1
  obtain ⟨x,hx,min⟩ := M.laws.foundation e (nonempty_set p)
  obtain ⟨g,hg,v⟩ := start a
  have gw : M.Map g M.omega M.omega := ⟨hg.1,fun i hi =>
    ⟨sub _ (hg.2 _ hi).1,(hg.2 _ hi).2⟩⟩
  obtain ⟨f,m,t⟩ := M.iterate gw (sub _ hx)
  have step (i) (hi : M.mem i M.omega) :=
    t.2 _ _ _ _ (m.2 _ hi).2 (gw.2 _ (m.2 _ hi).1).2 rfl
  have mem (j) (hj : M.mem j M.omega) : M.mem (M.app f j) e := by
    rcases M.pred _ hj with rfl|⟨i,h,rfl⟩
    · rw [map_at m t.1]
      exact hx
    · rw [map_at m (step i h)]
      exact (hg.2 _ (m.2 _ h).1).1
  have fe : M.Map f M.omega e := ⟨m.1,fun i hi => ⟨mem _ hi,(m.2 _ hi).2⟩⟩
  have lt : ∀ j, M.mem j M.omega →
      ∀ i z y, M.mem i j → M.atPair f i z → M.atPair f j y → M.mem z y := by
    refine M.induct (M.env f) (fun s => ∀ i z y, M.mem i (s 0) →
      M.atPair (s 1) i z → M.atPair (s 1) (s 0) y → M.mem z y) (by int16410) ?_ ?_
    · exact fun _ _ _ h => (M.laws.empty_spec _ h).elim
    · intro j hj ih
      change ∀ i z y, M.mem i j → M.atPair f i z → M.atPair f j y → M.mem z y at ih
      change ∀ i z y, M.mem i (M.succ j) → M.atPair f i z → M.atPair f (M.succ j) y → M.mem z y
      intro i z y ij b c
      have e' := (map_at m c).symm.trans (map_at m (step j hj))
      rw [e']
      have low := (v _ (m.2 _ hj).1).1
      rcases (M.mem_succ _ _).mp ij with l|rfl
      · exact M.omega_ord.2.1 _ (gw.2 _ (m.2 _ hj).1).1 _ low _ (ih _ _ _ l b (m.2 _ hj).2)
      · rw [← map_at m b]
        exact low
  have eq (i j z y) (b : M.atPair f i z) (c : M.atPair f j y) : M.mem i j ↔ M.mem z y := by
    have hi := pair_domain m b
    have hj := pair_domain m c
    refine ⟨fun h => lt _ hj.1 _ _ _ h b c,?_⟩
    intro l
    rcases M.omega_ord.2.2 _ _ hi.1 hj.1 with w|w|w
    · subst j
      rw [← map_at m b,← map_at m c] at l
      exact (not_self M _ l).elim
    · exact w
    · exact (not_self M _ (M.omega_ord.2.1 _ hi.2 _ (lt _ hi.1 _ _ _ w c b) _ l)).elim
  refine ⟨f,fe,?_,eq⟩
  intro j hj
  obtain ⟨T,b⟩ := M.cut M.omega (push f (M.env j))
    (fun s => ∃ z, M.atPair (s 1) (s 0) z ∧ M.mem (s 2) z) (by int16410)
  change ∀ i, M.mem i T ↔ M.mem i M.omega ∧ ∃ z, M.atPair f i z ∧ M.mem j z at b
  have non : ∃ i, M.mem i T := by
    apply Classical.byContradiction
    intro no
    have s : M.Map f M.omega (M.succ j) := by
      refine ⟨m.1,?_⟩
      intro i hi
      have h := m.2 i hi
      refine ⟨(M.mem_succ _ _).mpr ?_,h.2⟩
      rcases M.omega_ord.2.2 _ _ h.1 (sub _ hj) with d|d|d
      · exact .inr d
      · exact .inl d
      · exact (no ⟨i,(b _).mpr ⟨hi,_,h.2,d⟩⟩).elim
    have inj : M.InjOn f M.omega := by
      intro r u hr hu d
      have a' := m.2 r hr
      have b' := m.2 u hu
      rcases M.omega_ord.2.2 _ _ hr hu with l|l|l
      · exact l
      · have k := lt _ hu _ _ _ l a'.2 b'.2
        rw [d] at k
        exact (not_self M _ k).elim
      · have k := lt _ hr _ _ _ l b'.2 a'.2
        rw [d] at k
        exact (not_self M _ k).elim
    exact smaller M.omega_card (M.laws.infinity.1.2 _ (sub _ hj)) ⟨f,s,inj⟩
  obtain ⟨_,q⟩ := non
  obtain ⟨n,hn,l⟩ := M.laws.foundation T (nonempty_set q)
  obtain ⟨nat,z,r,tz⟩ := (b n).mp hn
  rcases M.pred _ nat with rfl|⟨i,hi,rfl⟩
  · rw [(map_at m r).symm.trans (map_at m t.1)] at tz
    exact (min _ tz hj).elim
  · rw [(map_at m r).symm.trans (map_at m (step i hi))] at tz
    obtain ⟨u,w⟩ := m.2 i hi
    rcases M.omega_ord.2.2 _ _ u (sub _ hj) with d|d|d
    · exact ⟨_,d ▸ w⟩
    · exact ((v _ u).2 _ hj d tz).elim
    · exact (l _ ((M.mem_succ _ _).mpr (.inr rfl)) ((b _).mpr ⟨hi,_,w,d⟩)).elim

end IU13B.ModelBT.Wadge
