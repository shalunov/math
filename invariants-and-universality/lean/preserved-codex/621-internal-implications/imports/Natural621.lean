import Ordinal621

open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {a b x y z i j n m : M.obj}

theorem ZF.succMem (h : ZF M) : M.mem x (M.succ a) ↔ M.mem x a ∨ x = a :=
  h.join_mem.trans (or_congr Iff.rfl (h.single _ _))

theorem ZF.succInj (h : ZF M) (e : M.succ a = M.succ b) : a = b := by
  have ha : M.mem a (M.succ a) := h.succMem.mpr (.inr rfl)
  have hb : M.mem b (M.succ b) := h.succMem.mpr (.inr rfl)
  rcases h.succMem.mp (show M.mem a (M.succ b) from e ▸ ha) with ab|ab
  · exact ((h.succMem.mp (show M.mem b (M.succ a) from e.symm ▸ hb)).resolve_left
      (h.asym ab)).symm
  · exact ab

theorem ZF.succNe (h : ZF M) (a : M.obj) : M.succ a ≠ M.empty :=
  fun e => h.empty a (e ▸ (show M.mem a (M.succ a) from h.succMem.mpr (.inr rfl)))

theorem ZF.zero (h : ZF M) : M.mem M.empty M.omega := h.infinity.1.1
theorem ZF.next (h : ZF M) (hn : M.mem n M.omega) : M.mem (M.succ n) M.omega :=
  h.infinity.1.2 n hn

theorem ZF.induct (h : ZF M) {P : M.obj → Prop} (d : D1 M P) (z : P M.empty)
    (step : ∀ n, M.mem n M.omega → P n → P (M.succ n)) (n) (hn : M.mem n M.omega) : P n := by
  obtain ⟨s,hs⟩ := h.sep M.omega d
  have hi : M.inductiveSet s := by
    refine ⟨(hs _).mpr ⟨h.zero,z⟩,?_⟩
    intro m hm
    obtain ⟨hm,pm⟩ := (hs m).mp hm
    exact (hs _).mpr ⟨h.next hm,step _ hm pm⟩
  exact ((hs _).mp (h.infinity.2 _ hi n hn)).2

theorem ZF.omegaTrans (h : ZF M) : M.isTrans M.omega := by
  have d : D1 M (fun n => M.sub n M.omega) := by
    intro C n hn
    unfold Sets.sub
    apply Ctx.all
    exact Ctx.imp (Ctx.mem C.head (Ctx.lift hn)) (Ctx.mem C.head (Ctx.const _ _))
  apply h.induct d
  · exact fun x hx => (h.empty x hx).elim
  · intro n hn ih x hx
    exact (h.succMem.mp hx).elim (ih x) (fun e => e.symm ▸ hn)

theorem ZF.succDef (h : ZF M) : D2 M (fun x y => y = M.succ x) := by
  intro C x y hx hy
  apply Ctx.congr (P := fun t => ∀ z, M.mem z (y t) ↔ M.mem z (x t) ∨ z = x t)
  · apply Ctx.all
    exact Ctx.iff (Ctx.mem C.head (Ctx.lift hy))
      (Ctx.disj (Ctx.mem C.head (Ctx.lift hx)) (Ctx.eq C.head (Ctx.lift hx)))
  · intro t
    exact ⟨fun e => h.ext _ _ (fun z => (e z).trans h.succMem.symm),
      fun e z => by rw [e]; exact h.succMem⟩

def Step (M : Sets.{u}) (x y v w : M.obj) : Prop :=
  v = M.succ x ∧ ∃ u, u = M.succ y ∧ w = M.succ u

theorem ZF.step (h : ZF M) (C : Ctx M) (x y v w : C.env → M.obj)
    (hx : C.Var x) (hy : C.Var y) (hv : C.Var v) (hw : C.Var w) :
    C.Pred (fun t => Step M (x t) (y t) (v t) (w t)) := by
  unfold Step
  refine Ctx.conj (h.succDef _ _ _ hx hv) ?_
  apply Ctx.ex
  exact Ctx.conj (h.succDef _ _ _ (Ctx.lift hy) C.head)
    (h.succDef _ _ _ C.head (Ctx.lift hw))

def Progression (M : Sets.{u}) (s : M.obj) : Prop :=
  M.atPair s M.empty M.empty ∧ ∀ x y v w, M.atPair s x y → Step M x y v w → M.atPair s v w

theorem ZF.progression (h : ZF M) : D1 M (Progression M) := by
  intro C s hs
  unfold Progression
  refine Ctx.conj (Ctx.edge h hs (C.const _) (C.const _)) ?_
  apply Ctx.all
  apply Ctx.all
  apply Ctx.all
  apply Ctx.all
  have a := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hs)))
  have x := Ctx.lift (Ctx.lift (Ctx.lift C.head))
  have y := Ctx.lift (Ctx.lift C.next.head)
  have v := Ctx.lift C.next.next.head
  have w := C.next.next.next.head
  exact Ctx.imp (Ctx.edge h a x y)
    (Ctx.imp (h.step _ _ _ _ _ x y v w) (Ctx.edge h a v w))

/-- Internal doubling relation as the intersection of all closed graphs.
The argument also applies to nonstandard model naturals. -/
def Twice (M : Sets.{u}) (x y : M.obj) : Prop :=
  ∀ s, Progression M s → M.atPair s x y

theorem ZF.twiceDef (h : ZF M) : D2 M (Twice M) := by
  intro C x y hx hy
  unfold Twice
  apply Ctx.all
  exact Ctx.imp (h.progression _ _ C.head)
    (Ctx.edge h C.head (Ctx.lift hx) (Ctx.lift hy))

theorem twiceZero (M : Sets.{u}) : Twice M M.empty M.empty := fun _ hs => hs.1

theorem Twice.succ (e : Twice M x y) : Twice M (M.succ x) (M.succ (M.succ y)) :=
  fun s hs => hs.2 _ _ _ _ (e s hs) ⟨rfl,_,rfl,rfl⟩

theorem ZF.twiceTotal (h : ZF M) (x : M.obj) (hx : M.mem x M.omega) :
    ∃ y, M.mem y M.omega ∧ Twice M x y := by
  have d : D1 M (fun x => ∃ y, M.mem y M.omega ∧ Twice M x y) := by
    intro C t ht
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) (h.twiceDef _ _ _ (Ctx.lift ht) C.head)
  apply h.induct d ⟨_,h.zero,twiceZero M⟩ _ x hx
  rintro n _ ⟨y,hy,ey⟩
  exact ⟨_,h.next (h.next hy),ey.succ⟩

theorem ZF.twiceCases (h : ZF M) (e : Twice M x y) :
    (x = M.empty ∧ y = M.empty) ∨ ∃ i j, Twice M i j ∧
      x = M.succ i ∧ y = M.succ (M.succ j) := by
  let R := fun v w => (v = M.empty ∧ w = M.empty) ∨ ∃ i j, Twice M i j ∧ Step M i j v w
  have dr : D2 M R := by
    intro C v w hv hw
    unfold R
    refine Ctx.disj (Ctx.conj (Ctx.eq hv (C.const _)) (Ctx.eq hw (C.const _))) ?_
    apply Ctx.ex
    apply Ctx.ex
    have i := Ctx.lift C.head
    have j := C.next.head
    exact Ctx.conj (h.twiceDef _ _ _ i j) (h.step _ _ _ _ _ i j
      (Ctx.lift (Ctx.lift hv)) (Ctx.lift (Ctx.lift hw)))
  have d : D1 M (fun p => ∃ v w, p = M.ordered v w ∧ R v w) := by
    intro C p hp
    apply Ctx.ex
    apply Ctx.ex
    have v := Ctx.lift C.head
    have w := C.next.head
    exact Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift hp)) v w) (dr _ _ _ v w)
  obtain ⟨s,hs⟩ := h.sep (box M M.omega M.omega) d
  have out {v w} (p : M.atPair s v w) : R v w := by
    obtain ⟨_,i,j,eq,rel⟩ := (hs _).mp p
    obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
    exact rel
  obtain ⟨P,hp⟩ := h.product M.omega M.omega
  have prog : Progression M P := by
    refine ⟨(hp.pair h).mpr ⟨h.zero,h.zero⟩,?_⟩
    rintro i j v w edge ⟨rfl,_,rfl,rfl⟩
    obtain ⟨hi,hj⟩ := (hp.pair h).mp edge
    exact (hp.pair h).mpr ⟨h.next hi,h.next (h.next hj)⟩
  have add {v w} (q : Twice M v w) (p : R v w) : M.atPair s v w := by
    obtain ⟨hv,hw⟩ := (hp.pair h).mp (q _ prog)
    exact (hs _).mpr ⟨h.in_box hv hw,v,w,rfl,p⟩
  have cl : Progression M s := by
    refine ⟨add (twiceZero M) (.inl ⟨rfl,rfl⟩),?_⟩
    rintro i j v w edge ⟨rfl,_,rfl,rfl⟩
    have q : Twice M i j := by
      rcases out edge with ⟨rfl,rfl⟩|⟨_,_,z,rfl,_,rfl,rfl⟩
      · exact twiceZero M
      · exact z.succ
    exact add q.succ (.inr ⟨_,_,q,rfl,_,rfl,rfl⟩)
  rcases out (e _ cl) with z|⟨i,j,t,rfl,_,rfl,rfl⟩
  · exact .inl z
  · exact .inr ⟨i,j,t,rfl,rfl⟩

end IU621
