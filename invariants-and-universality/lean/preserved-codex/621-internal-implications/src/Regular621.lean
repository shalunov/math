import Follow621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} [iu : IU611.ZF M] {x y z t n A : M.obj}

theorem ZF.banachGame (h : ZF M) (ad : IU611.AD M) (A : M.obj) :
    (∃ x n t, M.mem x (Cantor M) ∧ M.mem n M.omega ∧ DenseSequence M t ∧
      ∀ z, M.mem z (Cantor M) → Near M x n z → Meets M t z → M.mem z A) ∨
    ∃ t, DenseSequence M t ∧ ∀ z, M.mem z (Cantor M) → Meets M t z → ¬ M.mem z A := by
  obtain ⟨B,hb⟩ := IU611.powerMaps M.omega M.omega
  obtain ⟨L,N,_,ml,mn,_,onto⟩ := h.basis
  let b : Board M := ⟨B,hb,L,N,ml,mn,fun x n hn => by
    obtain ⟨i,hi,e,v,_⟩ := onto x n _ hn h.zero
    exact ⟨i,hi,e,v⟩⟩
  rcases b.game ad A with ⟨f,s,x,n,hx,hn,begin⟩|⟨f,s⟩
  · obtain ⟨t,dt,g⟩ := s.generic
    exact .inl ⟨x,n,t,hx,hn,dt,fun z hz near tz =>
      (s.follow hz (fun _ hu => begin _ _ hu near) (g z tz)).mpr rfl⟩
  · obtain ⟨t,dt,g⟩ := s.generic
    exact .inr ⟨t,dt,fun z hz tz v => Bool.false_ne_true
      ((s.follow hz (fun _ _ => ⟨fun _ e => (h.empty _ e).elim,
        fun _ e => (h.empty _ e).elim⟩) (g _ tz)).mp v)⟩

def TestList (M : Sets.{u}) (t : M.obj) : Prop :=
  ∀ i, M.mem i M.omega → DenseOpen M (Cantor M) (IU611.get M t i)

def TestsPass (M : Sets.{u}) (t x : M.obj) : Prop :=
  ∀ i, M.mem i M.omega → M.mem x (IU611.get M t i)

def ResidualAt (M : Sets.{u}) (A x : M.obj) : Prop :=
  ∃ n t, M.mem n M.omega ∧ TestList M t ∧
    ∀ z, M.mem z (Cantor M) → Near M x n z → TestsPass M t z → M.mem z A

omit iu in
theorem denseDef (M : Sets.{u}) : D1 M (DenseOpen M (Cantor M)) := by
  intro C _ v
  unfold DenseOpen Sets.sub
  refine Ctx.conj ?_ (Ctx.conj ?_ ?_)
  · apply Ctx.all
    exact Ctx.imp (Ctx.mem C.head (Ctx.lift v)) (Ctx.mem C.head (Ctx.const _ _))
  · apply Ctx.all
    refine Ctx.imp (Ctx.mem C.head (Ctx.lift v)) ?_
    apply Ctx.ex
    refine Ctx.conj (Ctx.mem C.next.head (Ctx.const _ _)) ?_
    apply Ctx.all
    have y := C.next.next.head
    exact Ctx.imp (Ctx.mem y (Ctx.const _ _))
      (Ctx.imp (nearDef M _ _ _ _ (Ctx.lift (Ctx.lift C.head)) (Ctx.lift C.next.head) y)
        (Ctx.mem y (Ctx.lift (Ctx.lift (Ctx.lift v)))))
  · apply Ctx.all
    refine Ctx.imp (Ctx.mem C.head (Ctx.const _ _)) ?_
    apply Ctx.all
    refine Ctx.imp (Ctx.mem C.next.head (Ctx.const _ _)) ?_
    apply Ctx.ex
    have y := C.next.next.head
    exact Ctx.conj (Ctx.mem y (Ctx.lift (Ctx.lift (Ctx.lift v))))
      (nearDef M _ _ _ _ (Ctx.lift (Ctx.lift C.head)) (Ctx.lift C.next.head) y)

theorem listDef (M : Sets.{u}) [iu : IU611.ZF M] : D1 M (TestList M) := by
  intro C _ v
  unfold TestList
  apply Ctx.all
  refine Ctx.imp (Ctx.mem C.head (Ctx.const _ _)) ?_
  apply ((Ctx.val v).up.get C.hd).bind (P := fun _ => DenseOpen M (Cantor M))
  exact denseDef M _ _ C.next.head

theorem passDef (M : Sets.{u}) [iu : IU611.ZF M] : D2 M (TestsPass M) := by
  intro C _ _ u v
  unfold TestsPass
  apply Ctx.all
  exact Ctx.imp (Ctx.mem C.head (Ctx.const _ _))
    ((Ctx.val v).up.memV ((Ctx.val u).up.get C.hd))

theorem residualDef (A : M.obj) : D1 M (ResidualAt M A) := by
  intro C _ v
  unfold ResidualAt
  apply Ctx.ex
  apply Ctx.ex
  refine Ctx.conj (Ctx.mem (Ctx.lift C.head) (Ctx.const _ _))
    (Ctx.conj (listDef M _ _ C.next.head) ?_)
  apply Ctx.all
  have w := C.next.next.head
  exact Ctx.imp (Ctx.mem w (Ctx.const _ _)) (Ctx.imp
    (nearDef M _ _ _ _ (Ctx.lift (Ctx.lift (Ctx.lift v))) (Ctx.lift (Ctx.lift C.head)) w)
    (Ctx.imp (passDef M _ _ _ (Ctx.lift C.next.head) w) (Ctx.mem w (Ctx.const _ _))))

omit iu in
theorem ResidualAt.openAt (r : ResidualAt M A x) :
    ∃ n, M.mem n M.omega ∧ ∀ z, Near M x n z → ResidualAt M A z := by
  obtain ⟨m,u,hm,hu,p⟩ := r
  exact ⟨m,hm,fun _ xz => ⟨m,u,hm,hu,fun _ hw zw => p _ hw (xz.chain zw)⟩⟩

theorem ZF.jointTest (h : ZF M) {u : M.obj} (dt : DenseSequence M t)
    (du : TestList M u) (x : M.obj) (hn : M.mem n M.omega) :
    ∃ z, M.mem z (Cantor M) ∧ Near M x n z ∧ Meets M t z ∧ TestsPass M u z := by
  let B := fun i z => ¬ (M.mem z (IU611.get M t i) ∧ M.mem z (IU611.get M u i))
  have db : D2 M B := by
    intro C _ _ v w
    exact Ctx.neg (Ctx.conj ((Ctx.val w).memV ((C.cn t).get (Ctx.val v)))
      ((Ctx.val w).memV ((C.cn u).get (Ctx.val v))))
  have thin (i) (hi : M.mem i M.omega) : SmallOne M (B i) := by
    intro y k hy hk
    obtain ⟨a,m,ha,hm,km,ya,p⟩ := h.refine (dt.2 _ hi) (du _ hi) hy hk
    refine ⟨a,m,ha,hm,km,ya,?_⟩
    intro z hz az no
    apply no
    rw [IU611.getMap dt.1 hi]
    exact p _ hz az
  obtain ⟨z,hz,xz,e⟩ := h.singleAvoid db thin x hn
  have good (i) (hi : M.mem i M.omega) :
      M.mem z (M.app t i) ∧ M.mem z (IU611.get M u i) := by
    rw [← IU611.getMap dt.1 hi]
    exact Classical.byContradiction (e i hi)
  exact ⟨z,hz,xz,fun _ hi => (good _ hi).1,fun _ hi => (good _ hi).2⟩

/-- Apply the game a second time to the disagreement with the union
of cylinders of local comeagerness. This needs no choice of witnesses
for a countable list of cylinders. -/
theorem ZF.regular (h : ZF M) (ad : IU611.AD M) (A : M.obj) :
    ∃ t, DenseSequence M t ∧ ∀ z, M.mem z (Cantor M) → Meets M t z →
      (M.mem z A ↔ ResidualAt M A z) := by
  let D := fun z => ¬ (M.mem z A ↔ ResidualAt M A z)
  have dd : D1 M D := fun C _ v => Ctx.neg (Ctx.iff (Ctx.mem v (C.const _)) (residualDef A _ _ v))
  obtain ⟨R,er⟩ := h.sep (Cantor M) dd
  rcases h.banachGame ad R with ⟨x,n,t,hx,hn,dt,yes⟩|⟨t,dt,no⟩
  · exfalso
    have bad (y) (hy : M.mem y (Cantor M)) (xy : Near M x n y) : ¬ ResidualAt M A y := by
      rintro ⟨m,u,hm,du,e⟩
      obtain ⟨l,hl,nl,ml⟩ := h.upper hn hm
      obtain ⟨z,hz,yz,tz,uz⟩ := h.jointTest dt du y hl
      have p := ((er _).mp (yes _ hz (xy.chain (yz.cut nl)) tz)).2
      exact p (iff_of_true (e _ hz (yz.cut ml) uz)
        ⟨m,u,hm,du,fun _ hw zw => e _ hw ((yz.cut ml).chain zw)⟩)
    apply bad _ hx (nearSelf _ _ _)
    refine ⟨n,t,hn,fun i hi => by rw [IU611.getMap dt.1 hi]; exact dt.2 _ hi,?_⟩
    intro z hz xz tz
    have mt : Meets M t z := by
      intro i hi
      rw [← IU611.getMap dt.1 hi]
      exact tz _ hi
    exact Classical.byContradiction fun na =>
      ((er _).mp (yes _ hz xz mt)).2 (iff_of_false na (bad _ hz xz))
  · exact ⟨t,dt,fun z hz tz => Classical.byContradiction fun e => no _ hz tz
      ((er _).mpr ⟨hz,e⟩)⟩

end IU621
