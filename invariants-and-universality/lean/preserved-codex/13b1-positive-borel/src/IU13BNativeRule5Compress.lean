import IU13BNativeRule5ScopedLogic
import IU13BNativeRule5RankOps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- Pair closure only concerns the smaller marker set. -/
structure Tags (V : ZFCModel.{0}) (Small : V.obj) : Prop where
  nat : V.sub V.omega Small
  pairs : ∀ i j, V.mem i Small → V.mem j Small → V.mem (V.ordered i j) Small

theorem level_tags {κ W : V.obj} (k : Inaccessible V κ) (w : levels V κ W) :
    Tags V (V.app W κ) :=
  ⟨fun _ i => w.ordinals k.1.1 (at_top _ _) _ (k.1.1.1 _ k.2.1 _ i),
    fun _ _ x y => rank_limit_closed_ordered w k.1.1 (inaccessible_no_last_rank k) x y⟩

theorem tag_injective
    {Small i x j y p : V.obj} (nat : V.sub V.omega Small)
    (pairs : ∀ u v, V.mem u Small → V.mem v Small → V.mem (V.ordered u v) Small)
    (iw : V.mem i Small)
    (a : NativeTaggedSlot V Small V.empty V.one i x p)
    (b : NativeTaggedSlot V Small V.empty V.one j y p) :
    i = j ∧ x = y := by
  have zero := nat _ V.laws.infinity.1.1
  have one : V.mem V.one Small := nat _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have ne : V.one ≠ V.empty := V.succ_ne V.empty
  have idx : i = j := by
    have atI := (a (V.ordered i V.empty)).mpr (.inr (.inl rfl))
    rcases (b _).mp atI with bad | eq | ⟨z,_,_,eq⟩
    · exact (bad.2 (pairs _ _ iw zero)).elim
    · exact (ordered_inj (M := V) eq).1
    · exact (ne (ordered_inj (M := V) eq).2.symm).elim
  subst j
  have sub {u v : V.obj}
      (c : NativeTaggedSlot V Small V.empty V.one i u p)
      (d : NativeTaggedSlot V Small V.empty V.one i v p) : V.sub u v := by
    intro z zu
    by_cases zs : V.mem z Small
    · have read := (c (V.ordered z V.one)).mpr (.inr (.inr ⟨z,zu,zs,rfl⟩))
      rcases (d _).mp read with bad | eq | ⟨t,tv,_,eq⟩
      · exact (bad.2 (pairs _ _ zs one)).elim
      · exact (ne (ordered_inj (M := V) eq).2).elim
      · exact (ordered_inj (M := V) eq).1.symm ▸ tv
    · have read := (c z).mpr (.inl ⟨zu,zs⟩)
      rcases (d z).mp read with good | eq | ⟨t,_,ts,eq⟩
      · exact good.1
      · exact (zs (eq.symm ▸ pairs _ _ iw zero)).elim
      · exact (zs (eq.symm ▸ pairs _ _ ts one)).elim
  exact ⟨rfl,V.laws.ext _ _ (fun z => ⟨sub a b z,sub b a z⟩)⟩

theorem tag_build {X Small i x : V.obj} (tg : Tags V Small) (sx : V.sub Small X)
    (iw : V.mem i Small) (xx : V.sub x X) :
      ∃ p, V.mem p (V.power X) ∧ NativeTaggedSlot V Small V.empty V.one i x p := by
    have zero := tg.nat _ V.laws.infinity.1.1
    have one : V.mem V.one Small := tg.nat _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
    obtain ⟨p,r⟩ := V.cut X (push x (push Small (push i (push V.empty (V.env V.one)))))
      (fun s => (V.mem (s 0) (s 1) ∧ ¬ V.mem (s 0) (s 2)) ∨ s 0 = V.ordered (s 3) (s 4) ∨
        ∃ z, V.mem z (s 1) ∧ V.mem z (s 2) ∧ s 0 = V.ordered z (s 5)) (by sets16410)
    change ∀ y, V.mem y p ↔ V.mem y X ∧ ((V.mem y x ∧ ¬ V.mem y Small) ∨
      y = V.ordered i V.empty ∨ ∃ z, V.mem z x ∧ V.mem z Small ∧ y = V.ordered z V.one) at r
    refine ⟨p,(V.laws.power_spec _ _).mpr (fun y yp => ((r y).mp yp).1),?_⟩
    intro y
    refine (r y).trans ⟨And.right,fun hy => ⟨?_,hy⟩⟩
    rcases hy with val | eq | ⟨z,_,zs,eq⟩
    · exact xx _ val.1
    · exact eq.symm ▸ sx _ (tg.pairs _ _ iw zero)
    · exact eq.symm ▸ sx _ (tg.pairs _ _ zs one)

/-- A common envelope for the members of all internally finitely many slot values. -/
theorem finite_envelope {β W a q Small : V.obj} (o : V.Ordinal β) (w : levels V β W)
    (sm : V.mem Small (V.app W β)) (qw : V.mem q V.omega)
    (am : V.Map a V.omega (V.app W β)) :
    ∃ b, V.mem b β ∧ V.sub Small (V.app W b) ∧
      ∀ i, V.mem i q → V.sub (V.app a i) (V.app W b) := by
  obtain ⟨_,wm⟩ := w.1
  obtain ⟨D,d⟩ := V.cut V.omega (push β (push W (push Small (V.env a))))
    (fun r => ∃ b y, V.mem b (r 1) ∧ V.atPair (r 2) b y ∧ V.sub (r 3) y ∧
      ∀ i x, V.mem i (r 0) → V.atPair (r 4) i x → V.sub x y) (by unfold Sets.sub; sets16410)
  change ∀ n, V.mem n D ↔ V.mem n V.omega ∧ ∃ b y, V.mem b β ∧ V.atPair W b y ∧
    V.sub Small y ∧ ∀ i x, V.mem i n → V.atPair a i x → V.sub x y at d
  have ind : V.inductiveSet D := by
    constructor
    · obtain ⟨b,bb,h⟩ := (w.2 _ (at_top _ _) _).mp sm
      exact (d _).mpr ⟨V.laws.infinity.1.1,b,_,bb,(wm.2 _ (below_top bb)).2,h,
        fun _ _ i _ => (V.laws.empty_spec _ i).elim⟩
    intro n nd
    obtain ⟨nw,b,y,bb,e,s,h⟩ := (d _).mp nd
    rw [← map_at wm e] at h s
    obtain ⟨c,cb,t⟩ := (w.2 _ (at_top _ _) _).mp (am.2 _ nw).1
    have common : ∃ r, V.mem r β ∧ V.sub (V.app W b) (V.app W r) ∧
        V.sub (V.app a n) (V.app W r) := by
      rcases o.2.2 _ _ bb cb with eq|lt|lt
      · exact ⟨b,bb,fun _ x => x,eq.symm ▸ t⟩
      · exact ⟨c,cb,w.mono o (below_top cb) lt,t⟩
      · exact ⟨b,bb,fun _ x => x,fun _ x => w.mono o (below_top bb) lt _ (t _ x)⟩
    obtain ⟨r,rb,inc,last⟩ := common
    refine (d _).mpr ⟨V.laws.infinity.1.2 _ nw,r,_,rb,(wm.2 _ (below_top rb)).2,
      fun _ x => inc _ (s _ x),?_⟩
    intro i x ii ix
    rcases (V.mem_succ _ _).mp ii with lt|rfl
    · exact fun _ z => inc _ (h _ _ lt ix _ z)
    · exact map_at am ix ▸ last
  obtain ⟨_,b,y,bb,e,s,h⟩ := (d _).mp (V.laws.infinity.2 _ ind _ qw)
  rw [← map_at wm e] at h s
  exact ⟨b,bb,s,fun _ iq => h _ _ iq (am.2 _ (V.omega_ord.1 _ qw _ iq)).2⟩

end IU13B1.RankClock.Rule5.Scope
