import Generic621
open IU16410
namespace IU621.Board
universe u
variable {M : Sets.{u}} [iu : IU611.ZF M] {b : Board M} {x y z A i f a d : M.obj}
  {first : Bool}
local infixl:80 " ◃ " => IU611.get M

def Chance (b : Board M) (first : Bool) (f z x i a : M.obj) : Prop :=
  ∃ y, b.Longer first f x i z y ∧ y ◃ i = a

theorem chanceDef (b : Board M) (first : Bool) (f z : M.obj) :
    D3 M (b.Chance first f z) := by
  intro C _ _ _ u v w
  unfold Chance
  apply Ctx.ex
  exact Ctx.conj (b.longerDef first f (Ctx.val u).up (Ctx.val v).up (C.next.cn z) C.hd)
    ((C.hd.get (Ctx.val v).up).eqV (Ctx.val w).up)

def Pick (M : Sets.{u}) (T : M.obj → Prop) (a : M.obj) : Prop :=
  (T a ∧ ∀ d, M.mem d M.omega → T d → a = d ∨ M.mem a d) ∨
    (a = M.empty ∧ ∀ d, M.mem d M.omega → ¬ T d)

theorem pickDef (b : Board M) (first : Bool) (f z : M.obj) :
    D3 M (fun x i => Pick M (b.Chance first f z x i)) := by
  intro C x i a u v w
  have e := b.chanceDef first f z
  have k := e _ _ _ _ (Ctx.lift u) (Ctx.lift v) C.head
  unfold Pick
  refine Ctx.disj (Ctx.conj (e _ _ _ _ u v w) ?_) (Ctx.conj (Ctx.eq w (C.const _)) ?_)
  · apply Ctx.all
    exact Ctx.imp (Ctx.mem C.head (Ctx.const _ _)) (Ctx.imp k
      (Ctx.disj (Ctx.eq (Ctx.lift w) C.head) (Ctx.mem (Ctx.lift w) C.head)))
  · apply Ctx.all
    exact Ctx.imp (Ctx.mem C.head (Ctx.const _ _)) (Ctx.neg k)

theorem pick {T : M.obj → Prop} (dt : D1 M T) :
    ∃ a, M.mem a M.omega ∧ Pick M T a := by
  have h := from611 M
  by_cases e : ∃ a, M.mem a M.omega ∧ T a
  · obtain ⟨s,hs⟩ := h.sep M.omega dt
    obtain ⟨a,ha,t⟩ := e
    obtain ⟨k,hk,least⟩ := h.minOrd h.omegaOrd (fun _ v => ((hs _).mp v).1)
      ⟨a,(hs _).mpr ⟨ha,t⟩⟩
    obtain ⟨hw,tk⟩ := (hs _).mp hk
    exact ⟨k,hw,.inl ⟨tk,fun _ hd td => least _ ((hs _).mpr ⟨hd,td⟩)⟩⟩
  · exact ⟨_,h.zero,.inr ⟨rfl,fun d hd t => e ⟨d,hd,t⟩⟩⟩

theorem Pick.unique {T U : M.obj → Prop} (p : Pick M T a) (q : Pick M U d)
    (ha : M.mem a M.omega) (hd : M.mem d M.omega) (e : ∀ k, T k ↔ U k) : a = d := by
  rcases p with ⟨u,m⟩ | ⟨rfl,t⟩ <;> rcases q with ⟨v,n⟩ | ⟨rfl,w⟩
  · exact (m d hd ((e d).mpr v)).elim id (fun l =>
      (n a ha ((e a).mp u)).elim Eq.symm (fun r => ((from611 M).asym l r).elim))
  · exact (w _ ha ((e a).mp u)).elim
  · exact (t _ hd ((e d).mpr v)).elim
  · rfl

theorem fixed (b : Board M) (first : Bool) (f z : M.obj) :
    ∃ x, M.mem x b.B ∧ ∀ i, M.mem i M.omega → Pick M (b.Chance first f z x i) (x ◃ i) := by
  have h := from611 M
  let T := b.Chance first f z
  let R := fun x y => ∀ i, M.mem i M.omega → Pick M (T x i) (y ◃ i)
  have dp := b.pickDef first f z
  have dr : D2 M R := by
    intro C x y u v
    unfold R
    apply Ctx.all
    exact Ctx.imp (Ctx.mem C.head (Ctx.const _ _))
      (Ctx.tri (R := fun x i => Pick M (T x i)) dp (Ctx.val u).up C.hd ((Ctx.val v).up.get C.hd))
  obtain ⟨g,mg,ev⟩ := h.graph b.B b.B dr (by
    intro x _
    obtain ⟨y,my,py⟩ := h.graph M.omega M.omega (R := fun i => Pick M (T x i))
      (fun C _ _ hi ha => dp _ _ _ _ (C.const x) hi ha) (by
        intro i _
        obtain ⟨a,ha,p⟩ := pick (T := T x i) (fun C _ w =>
          b.chanceDef first f z _ _ _ _ (C.const x) (C.const i) w)
        exact ⟨a,ha,p,fun _ hd q => q.unique p hd ha (fun _ => Iff.rfl)⟩)
    have e : R x y := fun i hi => by rw [IU611.getMap my hi]; exact py i hi
    exact ⟨y,(b.space _).mpr my,e,fun w hw u => IU611.streamEq ((b.space _).mp hw) my
      (fun i hi => (u i hi).unique (e i hi) (IU611.natVal b.space hw hi)
        (IU611.getVal my hi) (fun _ => Iff.rfl))⟩)
  have val (x) (hx : M.mem x b.B) : R x (g ◃ x) := by
    rw [IU611.getMap mg hx]
    exact ev x hx
  have step : IU611.Strict M b.B g := by
    intro i hi x y hx hy a
    have trans (x y) (xy : IU611.Agree M i x y) (k) : T x i k → T y i k := by
      rintro ⟨w,⟨hw,eq,r⟩,t⟩
      exact ⟨w,⟨hw,fun _ e => (xy _ e).symm.trans (eq _ e),r⟩,t⟩
    exact (val _ hx i hi).unique (val _ hy i hi)
      (IU611.natVal b.space (IU611.getVal mg hx) hi)
      (IU611.natVal b.space (IU611.getVal mg hy) hi)
      (fun _ => ⟨trans x y a _,trans y x (fun _ e => (a _ e).symm) _⟩)
  obtain ⟨x,hx,e⟩ := IU611.fixedPoint b.space mg step
  have v := val _ hx
  rw [e] at v
  exact ⟨x,hx,v⟩

theorem Strategy.follow (s : b.Strategy first A f) (hz : M.mem z (Cantor M))
    (start : ∀ x, M.mem x b.B → b.Safe first f x M.empty z)
    (generic : ∀ x i, M.mem x b.B → M.mem i M.omega → b.Good first f x i z) :
    M.mem z A ↔ first = true := by
  have h := from611 M
  obtain ⟨x,hx,ev⟩ := b.fixed first f z
  have step (i) (hi : M.mem i M.omega) (v : b.Safe first f x i z) :
      b.Safe first f x (M.succ i) z ∧ M.mem i (b.N ◃ (x ◃ i)) := by
    rcases ev i hi with ⟨⟨y,⟨hy,eq,l,w⟩,e⟩,_⟩ | ⟨_,no⟩
    · have a : IU611.Agree M (M.succ i) y x := by
        intro j hj
        rcases h.succMem.mp hj with t|rfl
        · exact (eq _ t).symm
        · exact e
      exact ⟨s.move hy hx (h.next hi) a w,e ▸ l⟩
    · obtain ⟨y,w⟩ := generic _ _ hx hi v
      exact (no _ (IU611.natVal b.space w.1 hi) ⟨y,w,rfl⟩).elim
  have all := h.induct (P := fun i => b.Safe first f x i z)
    (fun C _ u => b.safeDef first f _ _ _ _ (C.const x) u (C.const z))
    (start x hx) (fun _ hi v => (step _ hi v).1)
  refine s.win _ _ hx hz ⟨?_,?_⟩ (fun _ hi => (step _ hi (all _ hi)).2)
  · exact fun i hi => (all _ (h.next hi)).1 i (h.succMem.mpr (.inr rfl))
  · intro i hi
    apply (all _ (h.next hi)).2 i
    unfold front
    split
    · exact h.succMem.mpr (.inl (h.succMem.mpr (.inr rfl)))
    · exact h.succMem.mpr (.inr rfl)

end IU621.Board
