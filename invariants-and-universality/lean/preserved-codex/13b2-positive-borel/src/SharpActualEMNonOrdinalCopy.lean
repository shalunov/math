import SharpActualEMOffTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A v W Q D F T a b m i γ : V.obj}

/-- Transfer a membership pattern along two assignments with the same
equalities. Separation takes place in V. The fresh copy of the pattern
belongs to the marked level, even when the original x lies outside it. -/
theorem sharp_actual_em_nonordinal_copy (f : sharpEMCutFrame V A v W Q D F T)
    (lim : ¬ ∃ z, V.mem z v ∧ v = V.succ z) (ak : V.mem A W)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (same : ∀ h l, V.mem h V.omega → V.mem l V.omega →
      (V.app a h = V.app a l ↔ V.app b h = V.app b l))
    (mw : V.mem m V.omega) (x : V.obj) :
    ∃ y, V.mem y W ∧ ¬ V.mem y A ∧ ∀ h, V.mem h m →
      y ≠ V.app b h ∧ ¬ V.mem y (V.app b h) ∧
        (V.mem (V.app a h) x ↔ V.mem (V.app b h) y) := by
  obtain ⟨X,read⟩ := V.cut W (push m (push a (push b (V.env x))))
    (fun s => ∃ l u, V.mem l (s 1) ∧ V.atPair (s 2) l u ∧ V.atPair (s 3) l (s 0) ∧
      V.mem u (s 4)) (by int16410)
  change ∀ z, V.mem z X ↔ V.mem z W ∧ ∃ l u, V.mem l m ∧ V.atPair a l u ∧
    V.atPair b l z ∧ V.mem u x at read
  have matchX (h : V.obj) (hm : V.mem h m) :
      V.mem (V.app a h) x ↔ V.mem (V.app b h) X := by
    have hw := V.omega_ord.1 _ mw _ hm
    refine ⟨fun ax => (read _).mpr ⟨(bm.2 _ hw).1,h,_,hm,(am.2 _ hw).2,(bm.2 _ hw).2,ax⟩,?_⟩
    intro bx
    obtain ⟨_,l,u,lm,lu,lb,ux⟩ := (read _).mp bx
    have eq := (same h l hw (V.omega_ord.1 _ mw _ lm)).mpr (map_at bm lb).symm
    rw [eq,map_at am lu]
    exact ux
  obtain ⟨g,y,_,agree,yw,_,ya,copy⟩ := sharp_actual_em_profile_copy f lim ak bm mw X
  refine ⟨y,yw,ya,fun h hm => ?_⟩
  have q := copy _ (V.omega_ord.1 _ mw _ hm)
  rw [← agree _ hm] at q
  exact ⟨q.1,q.2.1,(matchX _ hm).trans q.2.2⟩

private def fixedBelow (V : ZFCModel.{0}) (i γ a n : V.obj) :=
  ∃ b, V.mem b i ∧ V.mem γ b ∧
    ∀ h y, V.mem h n → V.atPair a h y → V.mem y i → V.mem y b

/-- One ordinal strictly between γ and the limit i bounds every value
below i read in the internal prefix. The length may be nonstandard. -/
theorem sharp_actual_em_fixed_bound (oi : V.Ordinal i)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) (gi : V.mem γ i)
    (am : V.Map a V.omega W) (mw : V.mem m V.omega) :
    ∃ b, V.mem b i ∧ V.mem γ b ∧
      ∀ h, V.mem h m → V.mem (V.app a h) i → V.mem (V.app a h) b := by
  have next (z : V.obj) (zi : V.mem z i) : V.mem (V.succ z) i :=
    (sharp_em_succ_le (ord_mem oi zi) oi zi).resolve_left (fun e => lim ⟨z,zi,e.symm⟩)
  obtain ⟨Bad,read⟩ := V.cut V.omega (push i (push γ (V.env a)))
    (fun s => ¬ fixedBelow V (s 1) (s 2) (s 3) (s 0)) (by unfold fixedBelow; int16410)
  change ∀ n, V.mem n Bad ↔ V.mem n V.omega ∧ ¬ fixedBelow V i γ a n at read
  have bound : fixedBelow V i γ a m := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨n,nb,least⟩ := V.laws.foundation Bad (nonempty_set ((read _).mpr ⟨mw,bad⟩))
    obtain ⟨nw,fail⟩ := (read _).mp nb
    apply fail
    rcases V.pred n nw with rfl|⟨l,lw,rfl⟩
    · exact ⟨_,next _ gi,(V.mem_succ _ _).mpr (.inr rfl),fun _ _ h => (V.laws.empty_spec _ h).elim⟩
    have prev : fixedBelow V i γ a l := Classical.byContradiction fun no =>
      least _ ((V.mem_succ _ _).mpr (.inr rfl)) ((read _).mpr ⟨lw,no⟩)
    obtain ⟨b,bi,gb,old⟩ := prev
    have upper : ∃ c, V.mem c i ∧ V.sub b c ∧ (V.mem (V.app a l) i → V.mem (V.app a l) c) := by
      by_cases vi : V.mem (V.app a l) i
      · have vs : V.mem (V.app a l) (V.succ (V.app a l)) := (V.mem_succ _ _).mpr (.inr rfl)
        rcases oi.2.2 _ _ bi (next _ vi) with eq|bs|sb
        · exact ⟨b,bi,fun _ h => h,fun _ => eq.symm ▸ vs⟩
        · exact ⟨_,next _ vi,(ord_mem oi (next _ vi)).1 _ bs,fun _ => vs⟩
        · exact ⟨b,bi,fun _ h => h,fun _ => (ord_mem oi bi).1 _ sb _ vs⟩
      · exact ⟨b,bi,fun _ h => h,fun v => (vi v).elim⟩
    obtain ⟨c,ci,bc,cur⟩ := upper
    refine ⟨c,ci,bc _ gb,fun h y hn hy yi => ?_⟩
    rcases (V.mem_succ _ _).mp hn with hl|rfl
    · exact bc _ (old _ _ hl hy yi)
    rw [← map_at am hy] at yi ⊢
    exact cur yi
  obtain ⟨c,ci,gc,values⟩ := bound
  exact ⟨c,ci,gc,fun h hm => values _ _ hm (am.2 _ (V.omega_ord.1 _ mw _ hm)).2⟩

end IU13B2.Dyadic.InternalTree.Loom
