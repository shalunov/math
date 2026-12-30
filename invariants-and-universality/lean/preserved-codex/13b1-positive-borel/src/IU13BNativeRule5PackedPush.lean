import IU13BNativeRule5RegisterStretch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}} {U Low Small e a f b x β W : V.obj}

theorem unpack (tr : V.isTrans Low) (v : Valid V U Low Small V.omega V.empty V.one e) :
    ∃ a, Packs V Low Small e a ∧ ∃ X, V.mem X Low ∧
      ∀ i, V.mem i V.omega → V.sub (V.app a i) X := by
  obtain ⟨X,xl,v⟩ := v
  obtain ⟨a,row⟩ := V.relate V.omega Low
    (push Low (push Small (push V.empty (push V.one (V.env e)))))
    (fun r => ReadValue V (r 2) (r 3) (r 4) (r 5) (r 6) (r 0) (r 1))
    (by unfold ReadValue ScopedTaggedRead ScopedTaggedSlot; sets16410)
  change V.Rel V.omega Low a (ReadValue V Low Small V.empty V.one e) at row
  obtain ⟨am,read⟩ := row.map (by
    intro i iw
    obtain ⟨x,xm,_,rx⟩ := v i iw
    exact ⟨x,xm,rx,fun _ ym ry => value_unique tr ym xm ry rx⟩)
  refine ⟨a,⟨am,read⟩,X,xl,?_⟩
  intro i iw
  obtain ⟨x,xm,xs,rx⟩ := v i iw
  rw [value_unique tr (am.2 _ iw).1 xm (read _ iw) rx]
  exact xs

theorem packed_entry {j : V.obj} (tr : V.isTrans Low) (pk : Packs V Low Small e a)
    (jw : V.mem j V.omega) (xl : V.mem x Low) :
    ReadValue V Low Small V.empty V.one e j x ↔ V.atPair a j x := by
  exact ⟨fun r => value_unique tr (pk.1.2 _ jw).1 xl (pk.2 _ jw) r ▸ (pk.1.2 _ jw).2,
    fun t => map_at pk.1 t ▸ pk.2 _ jw⟩

theorem scoped_next_iff {i j : V.obj} (tr : V.isTrans U) (iu : V.mem i U) (ju : V.mem j U) :
    ScopedNext V U i j ↔ j = V.succ i := by
  constructor
  · intro h
    apply V.laws.ext
    intro z
    rw [V.mem_succ]
    exact ⟨fun zj => (h _ (tr _ ju _ zj)).mp zj,fun a =>
      (h _ (a.elim (fun zi => tr _ iu _ zi) (fun eq => eq.symm ▸ iu))).mpr a⟩
  · rintro rfl
    exact fun _ _ => V.mem_succ _ _

theorem shift_iff (tu : V.isTrans U) (wu : V.sub V.omega U)
    (tr : V.isTrans Low) (pk : Packs V Low Small e a)
    (pb : Packs V Low Small f b) (xl : V.mem x Low) :
    StackShift V U Low Small V.omega V.empty V.one e f x ↔ Frame.Shift V a b x := by
  unfold StackShift Frame.Shift
  rw [packed_entry tr pb V.laws.infinity.1.1 xl]
  apply and_congr_right
  intro _
  constructor
  · intro h i iw
    have sw := V.laws.infinity.1.2 _ iw
    exact (packed_entry tr pb sw (pk.1.2 _ iw).1).mp
      (h i iw _ sw _ (pk.1.2 _ iw).1 (fun _ _ => V.mem_succ _ _) (pk.2 _ iw))
  · intro h i iw j jw y yl step read
    rw [(scoped_next_iff tu (wu _ iw) (wu _ jw)).mp step]
    exact (packed_entry tr pb (V.laws.infinity.1.2 _ iw) yl).mpr
      (map_at pk.1 ((packed_entry tr pk iw yl).mp read) ▸ h _ iw)

theorem pack_envelope (o : V.Ordinal β) (w : levels V β W)
    (tg : Tags V Small) (sp : V.mem (V.power Small) (V.app W β))
    (am : V.Map a V.omega (V.app W β)) {X : V.obj} (xl : V.mem X (V.app W β))
    (scope : ∀ j, V.mem j V.omega → V.sub (V.app a j) X) :
    ∃ e, V.mem e (V.app W β) ∧ Valid V U (V.app W β) Small V.omega V.empty V.one e ∧
      Packs V (V.app W β) Small e a := by
  obtain ⟨i,ib,p⟩ := (w.2 _ (at_top _ _) _).mp sp
  obtain ⟨j,jb,l⟩ := (w.2 _ (at_top _ _) _).mp xl
  have si := p Small ((V.laws.power_spec _ _).mpr fun _ h => h)
  have both : ∃ r, V.mem r β ∧ V.mem Small (V.app W r) ∧ V.sub X (V.app W r) := by
    rcases o.2.2 _ _ ib jb with eq|lt|gt
    · exact ⟨j,jb,eq ▸ si,l⟩
    · exact ⟨j,jb,w.mono o (below_top jb) lt _ si,l⟩
    · exact ⟨i,ib,si,fun _ z => w.mono o (below_top ib) gt _ (l _ z)⟩
  obtain ⟨r,rb,sr,xr⟩ := both
  obtain ⟨e,el,pk⟩ := pack_bounded_stack o w tg rb sr am (fun j jw _ u => xr _ (scope _ jw _ u))
  exact ⟨e,el,⟨X,xl,fun _ h => ⟨_,(am.2 _ h).1,scope _ h,pk.2 _ h⟩⟩,pk⟩

theorem push_valid (o : V.Ordinal β) (w : levels V β W)
    (tg : Tags V Small) (sp : V.mem (V.power Small) (V.app W β))
    {X : V.obj} (xl : V.mem X (V.app W β))
    (scope : ∀ j, V.mem j V.omega → V.sub (V.app a j) X)
    (bm : V.Map b V.omega (V.app W β)) (sh : Frame.Shift V a b x)
    (value : V.mem x (V.app W β)) :
    ∃ f, V.mem f (V.app W β) ∧ Valid V U (V.app W β) Small V.omega V.empty V.one f ∧
      Packs V (V.app W β) Small f b := by
  obtain ⟨i,ib,p⟩ := (w.2 _ (at_top _ _) _).mp value
  obtain ⟨j,jb,l⟩ := (w.2 _ (at_top _ _) _).mp xl
  have both : ∃ r, V.mem r β ∧ V.sub x (V.app W r) ∧ V.sub X (V.app W r) := by
    rcases o.2.2 _ _ ib jb with eq|lt|gt
    · exact ⟨j,jb,eq ▸ p,l⟩
    · exact ⟨j,jb,fun _ z => w.mono o (below_top jb) lt _ (p _ z),l⟩
    · exact ⟨i,ib,p,fun _ z => w.mono o (below_top ib) gt _ (l _ z)⟩
  obtain ⟨r,rb,xr,inc⟩ := both
  apply pack_envelope o w tg sp bm (X := V.app W r)
    ((w.2 _ (at_top _ _) _).mpr ⟨r,rb,fun _ z => z⟩)
  intro n nw
  rcases V.pred n nw with rfl|⟨m,mw,rfl⟩
  · rw [map_at bm sh.1]
    exact xr
  · rw [map_at bm (sh.2 _ mw)]
    exact fun _ z => inc _ (scope _ mw _ z)

theorem pack_valid_prefix (o : V.Ordinal β) (w : levels V β W)
    (tg : Tags V Small) (sp : V.mem (V.power Small) (V.app W β))
    {q h : V.obj} (qw : V.mem q V.omega)
    (cut : NativePaddedDcpPrefix V (V.app W β) V.omega V.empty q h a) :
    ∃ e, V.mem e (V.app W β) ∧ Valid V U (V.app W β) Small V.omega V.empty V.one e ∧
      Packs V (V.app W β) Small e a := by
  obtain ⟨r,rb,_,inc⟩ := finite_envelope o w sp qw cut.1
  apply pack_envelope o w tg sp cut.1 (X := V.app W r)
    ((w.2 _ (at_top _ _) _).mpr ⟨r,rb,fun _ z => z⟩)
  intro j jw
  by_cases jq : V.mem j q
  · exact inc _ jq
  rw [map_at cut.1 (cut.2.2 _ jw jq)]
  exact fun _ m => (V.laws.empty_spec _ m).elim

end IU13B1.RankClock.Rule5.Scope
