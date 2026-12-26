import InternalBinaryRows16410

/-! The actual two-axis omega1-rank table on omega2 by omega2. The
j_y injections, common-factor fiber, and predecessor cut are all
internal objects. No purely ambient rank array is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

namespace IU16410.CentralPool
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem below_successor_cardinal {mu theta a : M.obj} (next : M.Next mu theta)
    (ha : M.mem a theta) : M.AtMost a mu := by
  obtain ⟨b,cb,e,loc⟩ := initial (ord_mem next.1.1 ha)
  have bt := loc.elim (fun e => e.symm ▸ ha) (fun l => next.1.1.1 _ ha _ l)
  rcases next.1.1.2.2 _ _ bt next.2.1 with e'|l|l
  · exact e' ▸ small_of_equinum e
  · exact ZFCModel.trans (small_of_equinum e) (sub_bound (next.1.1.2.1 _ next.2.1 _ l))
  · rcases next.2.2 _ cb l with e|p
    · exact (not_self M _ (e.symm ▸ bt)).elim
    · exact (not_self M _ (next.1.1.2.1 _ bt _ p _ bt)).elim

private theorem open_ordinal_rel {A k : M.obj} (ok : M.Ordinal k) (sub : M.sub A k) :
    ∃ R, M.WellOrder A R ∧ ∀ x y, M.mem x A → M.mem y A → (M.atPair R x y ↔ M.mem x y) := by
  obtain ⟨R,hR⟩ := M.relate A A (M.env k) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  have read (x y) (hx : M.mem x A) (hy : M.mem y A) : M.atPair R x y ↔ M.mem x y := hR.2 _ _ hx hy
  refine ⟨R,⟨?_ ,?_ ,?_⟩,read⟩
  · intro x y hx hy
    rw [read x y hx hy,read y x hy hx]
    exact ok.2.2 _ _ (sub _ hx) (sub _ hy)
  · exact fun x hx r => not_self M x ((read x x hx hx).mp r)
  · rintro B ba ⟨y,hy⟩
    obtain ⟨x,hx,min⟩ := M.laws.foundation B (nonempty_set hy)
    exact ⟨x,hx,fun z hz zx => min z ((read z x (ba _ hz) (ba _ hx)).mp zx) hz⟩

private theorem family_injections : ∃ bank Z, M.Map bank M.omegaTwo Z ∧
    ∀ y, M.mem y M.omegaTwo → M.Map (M.app bank y) y M.omegaOne ∧
      M.InjOn (M.app bank y) y := by
  obtain ⟨P,hP⟩ := M.cartesian M.omegaTwo M.omegaOne
  obtain ⟨r,hr⟩ := M.relate M.omegaTwo (M.power P) (M.env M.omegaOne)
    (fun s => M.Map (s 1) (s 0) (s 2) ∧ M.InjOn (s 1) (s 0)) (by sets16410)
  change M.Rel M.omegaTwo (M.power P) r (fun y f => M.Map f y M.omegaOne ∧ M.InjOn f y) at hr
  obtain ⟨bank,bm,bread⟩ := select hr (fun y hy => by
    obtain ⟨f,fm,fi⟩ := below_successor_cardinal M.laws.omegaTwo_spec hy
    refine ⟨f,(M.laws.power_spec _ _).mpr ?_,fm,fi⟩
    intro w hw
    obtain ⟨x,hx,e⟩ := fm.1 _ hw
    exact (hP _).mpr ⟨x,_,M.laws.omegaTwo_spec.1.1.1 _ hy _ hx,(fm.2 _ hx).1,e⟩)
  exact ⟨bank,M.power P,bm,bread⟩

def RankedSquare (M : ZFCModel.{0}) (P w bank : M.obj) : Prop :=
  M.Map w P M.omegaOne ∧ ∃ Z, M.Map bank M.omegaTwo Z ∧
    (∀ y, M.mem y M.omegaTwo → M.Map (M.app bank y) y M.omegaOne ∧ M.InjOn (M.app bank y) y) ∧
    ∀ x y, M.mem y M.omegaTwo → M.mem x y →
      M.app w (M.ordered x y) = M.app (M.app bank y) x

theorem ranked_square_exists {P : M.obj} (hP : M.Product M.omegaTwo M.omegaTwo P) :
    ∃ w bank, RankedSquare M P w bank := by
  obtain ⟨bank,Z,bm,bread⟩ := family_injections (M := M)
  obtain ⟨r,hr⟩ := M.relate P M.omegaOne (push bank (M.env M.empty))
    (fun s => ∃ x y, s 0 = M.ordered x y ∧
      ((M.mem x y ∧ ∃ f, M.atPair (s 2) y f ∧ M.atPair f x (s 1)) ∨
        (¬M.mem x y ∧ s 1 = s 3))) (by sets16410)
  change M.Rel P M.omegaOne r (fun z v => ∃ x y, z = M.ordered x y ∧
    ((M.mem x y ∧ ∃ f, M.atPair bank y f ∧ M.atPair f x v) ∨
      (¬M.mem x y ∧ v = M.empty))) at hr
  have zero : M.mem M.empty M.omegaOne :=
    M.laws.omegaOne_spec.1.1.1 _ M.laws.omegaOne_spec.2.1 _ M.laws.infinity.1.1
  obtain ⟨w,wm,read⟩ := select hr (fun z hz => by
    obtain ⟨x,y,_,hy,rfl⟩ := (hP z).mp hz
    by_cases h : M.mem x y
    · exact ⟨_,((bread y hy).1.2 _ h).1,x,y,rfl,.inl ⟨h,_,(bm.2 _ hy).2,((bread y hy).1.2 _ h).2⟩⟩
    · exact ⟨_,zero,x,y,rfl,.inr ⟨h,rfl⟩⟩)
  refine ⟨w,bank,wm,Z,bm,bread,fun x y hy hxy => ?_⟩
  obtain ⟨u,v,e,h⟩ := read _ ((hP _).mpr
    ⟨x,y,M.laws.omegaTwo_spec.1.1.1 _ hy _ hxy,hy,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  rcases h with ⟨_,j,bj,jx⟩|⟨no,_⟩
  · exact (map_at (bread y hy).1 ((map_at bm bj).symm ▸ jx)).symm
  · exact (no hxy).elim

private theorem two_functions_large_fiber {h g : M.obj}
    (H : M.Map h M.omegaTwo M.omegaOne) (G : M.Map g M.omegaTwo M.omegaOne) :
    ∃ X a b, M.mem a M.omegaOne ∧ M.mem b M.omegaOne ∧ ¬M.AtMost X M.omegaOne ∧
      ∀ x, M.mem x X ↔ M.mem x M.omegaTwo ∧ M.app h x = a ∧ M.app g x = b := by
  classical
  obtain ⟨P,hP⟩ := M.cartesian M.omegaOne M.omegaOne
  have smallP : M.AtMost P M.omegaOne :=
    square ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ hP
  obtain ⟨r,hr⟩ := M.relate P M.omegaTwo (push h (M.env g))
    (fun s => ∃ a b, s 0 = M.ordered a b ∧ M.atPair (s 2) (s 1) a ∧ M.atPair (s 3) (s 1) b)
    (by sets16410)
  change M.Rel P M.omegaTwo r (fun z x => ∃ a b, z = M.ordered a b ∧ M.atPair h x a ∧ M.atPair g x b) at hr
  have cover (x) (hx : M.mem x M.omegaTwo) : ∃ z, M.mem z P ∧ M.atPair r z x := by
    have p := (hP (M.ordered (M.app h x) (M.app g x))).mpr
      ⟨_,_,(H.2 _ hx).1,(G.2 _ hx).1,rfl⟩
    exact ⟨_,p,(hr.2 _ _ p hx).mpr ⟨_,_,rfl,(H.2 _ hx).2,(G.2 _ hx).2⟩⟩
  apply Classical.byContradiction
  intro non
  have small (i) (hi : M.mem i P) (X) (hx : ∀ x, M.mem x X ↔
      M.mem x M.omegaTwo ∧ M.atPair r i x) : M.AtMost X M.omegaOne := by
    obtain ⟨a,b,ha,hb,rfl⟩ := (hP i).mp hi
    apply Classical.byContradiction
    intro large
    apply non
    refine ⟨X,a,b,ha,hb,large,fun x => (hx x).trans (and_congr_right ?_)⟩
    intro hx'
    refine (hr.2 _ _ hi hx').trans ⟨?_,?_⟩
    · rintro ⟨c,d,eq,hc,hd⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      exact ⟨map_at H hc,map_at G hd⟩
    · rintro ⟨e,f⟩
      exact ⟨a,b,rfl,e ▸ (H.2 _ hx').2,f ▸ (G.2 _ hx').2⟩
  exact smaller M.laws.omegaTwo_spec.1 M.laws.omegaTwo_spec.2.1
    (cover_bound ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ smallP cover small)

/-- On the actual ω₂×ω₂ table some input rank exceeds both of any two
purported ω₁-valued coordinate bounds. The contradiction occurs in a
genuine internally coded common constant fiber. -/
theorem ranked_square_unbounded {P w bank h g : M.obj} (_hP : M.Product M.omegaTwo M.omegaTwo P)
    (W : RankedSquare M P w bank) (H : M.Map h M.omegaTwo M.omegaOne)
    (G : M.Map g M.omegaTwo M.omegaOne) :
    ∃ x y, M.mem x M.omegaTwo ∧ M.mem y M.omegaTwo ∧
      M.mem (M.app h x) (M.app w (M.ordered x y)) ∧ M.mem (M.app g y) (M.app w (M.ordered x y)) := by
  classical
  obtain ⟨X,a,b,ha,hb,large,read⟩ := two_functions_large_fiber H G
  obtain ⟨R,wR,readR⟩ := open_ordinal_rel M.laws.omegaTwo_spec.1.1 (fun z hz => ((read z).mp hz).1)
  have seg : ∃ y, M.mem y X ∧ ∃ Y, M.sub Y X ∧
      (∀ x, M.mem x Y → M.atPair R x y) ∧ M.AtMost M.omegaOne Y := by
    apply Classical.byContradiction
    intro fail
    apply large
    apply wellOrder_bound wR M.laws.omegaOne_spec.1.1
    intro y hy Y sub lt big
    exact fail ⟨y,hy,Y,sub,lt,big⟩
  obtain ⟨y,yX,Y,sub,lt,big⟩ := seg
  have yθ := ((read y).mp yX).1
  have rankSource : ∀ x, M.mem x Y → M.mem x y :=
    fun x hx => (readR _ _ (sub x hx) yX).mp (lt x hx)
  obtain ⟨_,Z,bm,bread,wr⟩ := W
  let f := M.app bank y
  have fm := (bread y yθ).1
  have fi := (bread y yθ).2
  obtain ⟨c,hc,ac,bc⟩ : ∃ c, M.mem c M.omegaOne ∧
      (a = c ∨ M.mem a c) ∧ (b = c ∨ M.mem b c) := by
    rcases M.laws.omegaOne_spec.1.1.2.2 a b ha hb with eq|e|e
    · exact ⟨b,hb,.inl eq,.inl rfl⟩
    · exact ⟨b,hb,.inr e,.inl rfl⟩
    · exact ⟨a,ha,.inl rfl,.inr e⟩
  obtain ⟨v,hv,cv⟩ := larger (M := M)
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ hc
  apply Classical.byContradiction
  intro fail
  have small : ∀ x, M.mem x Y → M.mem (M.app f x) v := by
    intro x hx
    obtain ⟨xt,ax,_⟩ := (read x).mp (sub x hx)
    have byy := ((read y).mp yX).2.2
    have fxω := (fm.2 _ (rankSource x hx)).1
    have ex := wr x y yθ (rankSource x hx)
    rcases M.laws.omegaOne_spec.1.1.2.2 _ _ fxω hv with e|l|l
    · exact (fail ⟨x,y,xt,yθ,by
        rw [ex,ax,e]
        exact ac.elim (fun t => t.symm ▸ cv)
          (fun t => M.laws.omegaOne_spec.1.1.2.1 _ hv _ cv _ t),by
        rw [ex,byy,e]
        exact bc.elim (fun t => t.symm ▸ cv)
          (fun t => M.laws.omegaOne_spec.1.1.2.1 _ hv _ cv _ t)⟩).elim
    · exact l
    · have vv (u) (h : u = c ∨ M.mem u c) : M.mem u v := h.elim (fun t => t.symm ▸ cv)
        (fun t => M.laws.omegaOne_spec.1.1.2.1 _ hv _ cv _ t)
      exact (fail ⟨x,y,xt,yθ,by
        rw [ex,ax]
        exact M.laws.omegaOne_spec.1.1.2.1 _ fxω _ l _ (vv a ac),by
        rw [ex,byy]
        exact M.laws.omegaOne_spec.1.1.2.1 _ fxω _ l _ (vv b bc)⟩).elim
  obtain ⟨r,hr⟩ := M.relate Y v (M.env f) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel Y v r (fun x y => M.atPair f x y) at hr
  have le : M.AtMost Y v := disjoint_codes hr
    (fun x hx => ⟨_,small x hx,(fm.2 _ (rankSource x hx)).2⟩)
    (fun x y z hx hy _ p q => fi _ _ (rankSource x hx) (rankSource y hy) ((map_at fm p).trans (map_at fm q).symm))
  exact smaller M.laws.omegaOne_spec.1 hv (ZFCModel.trans big le)

end IU16410.CentralPool

#print axioms IU16410.CentralPool.ranked_square_exists
#print axioms IU16410.CentralPool.ranked_square_unbounded
