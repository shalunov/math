import Labels621
open IU16410
namespace IU621
universe u

def Fork (M : Sets.{u}) (P y n : M.obj) : Prop :=
  ∃ z, M.mem z P ∧ Near M y n z ∧ ¬ (M.mem n y ↔ M.mem n z)

/-- Increment exactly when there is a genuine binary choice. -/
def Tick (M : Sets.{u}) (P y n i j : M.obj) : Prop :=
  (Fork M P y n ∧ j = M.succ i) ∨ (¬ Fork M P y n ∧ j = i)

def Running (M : Sets.{u}) (P y s : M.obj) : Prop :=
  M.atPair s M.empty M.empty ∧ ∀ n i k j,
    M.mem n M.omega → M.mem i M.omega → M.atPair s n i →
    k = M.succ n → Tick M P y n i j → M.atPair s k j

def RankAt (M : Sets.{u}) (P y n i : M.obj) : Prop :=
  ∀ s, Running M P y s → M.atPair s n i

variable {M : Sets.{u}} {P y z x n m i j k a b : M.obj}

theorem nearDef (M : Sets.{u}) : D3 M (Near M) := by
  intro C x n y hx hn hy
  unfold Near
  apply Ctx.all
  exact Ctx.imp (Ctx.mem C.head (Ctx.lift hn))
    (Ctx.iff (Ctx.mem C.head (Ctx.lift hx)) (Ctx.mem C.head (Ctx.lift hy)))

theorem forkDef (M : Sets.{u}) (P : M.obj) : D2 M (Fork M P) := by
  intro C y n hy hn
  unfold Fork
  apply Ctx.ex
  exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
    (Ctx.conj (nearDef M _ _ _ _ (Ctx.lift hy) (Ctx.lift hn) C.head)
      (Ctx.neg (Ctx.iff (Ctx.mem (Ctx.lift hn) (Ctx.lift hy)) (Ctx.mem (Ctx.lift hn) C.head))))

theorem ZF.tickDef (h : ZF M) (P : M.obj) (C : Ctx M) (y n i j : C.env → M.obj)
    (hy : C.Var y) (hn : C.Var n) (hi : C.Var i) (hj : C.Var j) :
    C.Pred (fun t => Tick M P (y t) (n t) (i t) (j t)) := by
  have f := forkDef M P _ _ _ hy hn
  exact Ctx.disj (Ctx.conj f (h.succDef _ _ _ hi hj))
    (Ctx.conj (Ctx.neg f) (Ctx.eq hj hi))

theorem ZF.runningDef (h : ZF M) (P : M.obj) : D2 M (Running M P) := by
  intro C y s hy hs
  unfold Running
  refine Ctx.conj (Ctx.edge h hs (C.const _) (C.const _)) ?_
  apply Ctx.all
  apply Ctx.all
  apply Ctx.all
  apply Ctx.all
  have n := Ctx.lift (Ctx.lift (Ctx.lift C.head))
  have i := Ctx.lift (Ctx.lift C.next.head)
  have k := Ctx.lift C.next.next.head
  have j := C.next.next.next.head
  have s := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hs)))
  have y := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hy)))
  exact Ctx.imp (Ctx.mem n (Ctx.const _ _)) (Ctx.imp (Ctx.mem i (Ctx.const _ _))
    (Ctx.imp (Ctx.edge h s n i) (Ctx.imp (h.succDef _ _ _ n k)
      (Ctx.imp (h.tickDef P _ _ _ _ _ y n i j) (Ctx.edge h s k j)))))

theorem ZF.rankDef (h : ZF M) (P : M.obj) : D3 M (RankAt M P) := by
  intro C y n i hy hn hi
  unfold RankAt
  apply Ctx.all
  exact Ctx.imp (h.runningDef _ _ _ _ (Ctx.lift hy) C.head)
    (Ctx.edge h C.head (Ctx.lift hn) (Ctx.lift hi))

theorem rankZero (M : Sets.{u}) (P y : M.obj) : RankAt M P y M.empty M.empty :=
  fun _ s => s.1

theorem RankAt.step (r : RankAt M P y n i) (hn : M.mem n M.omega)
    (hi : M.mem i M.omega) (e : Tick M P y n i j) : RankAt M P y (M.succ n) j :=
  fun s t => t.2 _ _ _ _ hn hi (r s t) rfl e

theorem ZF.rankTotal (h : ZF M) (P y : M.obj) (hn : M.mem n M.omega) :
    ∃ i, M.mem i M.omega ∧ RankAt M P y n i := by
  have d : D1 M (fun n => ∃ i, M.mem i M.omega ∧ RankAt M P y n i) := by
    intro C n hn
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (h.rankDef _ _ _ _ _ (Ctx.const _ _) (Ctx.lift hn) C.head)
  apply h.induct d ⟨_,h.zero,rankZero M P y⟩ _ _ hn
  rintro n hn ⟨i,hi,r⟩
  by_cases e : Fork M P y n
  · exact ⟨_,h.next hi,r.step hn hi (.inl ⟨e,rfl⟩)⟩
  · exact ⟨_,hi,r.step hn hi (.inr ⟨e,rfl⟩)⟩

theorem ZF.rankCases (h : ZF M) (r : RankAt M P y n i) :
    (n = M.empty ∧ i = M.empty) ∨ ∃ m j, M.mem m M.omega ∧ M.mem j M.omega ∧
      RankAt M P y m j ∧ n = M.succ m ∧ Tick M P y m j i := by
  let T := fun n i => (n = M.empty ∧ i = M.empty) ∨
    ∃ m j, M.mem m M.omega ∧ M.mem j M.omega ∧ RankAt M P y m j ∧
      n = M.succ m ∧ Tick M P y m j i
  have dt : D2 M T := by
    intro C n i hn hi
    unfold T
    refine Ctx.disj (Ctx.conj (Ctx.eq hn (C.const _)) (Ctx.eq hi (C.const _))) ?_
    apply Ctx.ex
    apply Ctx.ex
    have m := Ctx.lift C.head
    have j := C.next.head
    exact Ctx.conj (Ctx.mem m (Ctx.const _ _)) (Ctx.conj (Ctx.mem j (Ctx.const _ _))
      (Ctx.conj (h.rankDef P _ _ _ _ (Ctx.const _ _) m j)
        (Ctx.conj (h.succDef _ _ _ m (Ctx.lift (Ctx.lift hn)))
          (h.tickDef P _ _ _ _ _ (Ctx.const _ _) m j (Ctx.lift (Ctx.lift hi))))))
  have d : D1 M (fun t => ∃ n i, t = M.ordered n i ∧ T n i) := by
    intro C t ht
    apply Ctx.ex
    apply Ctx.ex
    have n := Ctx.lift C.head
    have i := C.next.head
    exact Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift ht)) n i) (dt _ _ _ n i)
  obtain ⟨s,hs⟩ := h.sep (box M M.omega M.omega) d
  have out {n i} (e : M.atPair s n i) : T n i := by
    obtain ⟨_,_,_,eq,t⟩ := (hs _).mp e
    obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
    exact t
  have ins {n i} (t : T n i) : M.atPair s n i := by
    refine (hs _).mpr ⟨?_,n,i,rfl,t⟩
    rcases t with ⟨rfl,rfl⟩|⟨_,_,hn,hi,_,rfl,(⟨_,rfl⟩|⟨_,rfl⟩)⟩
    · exact h.in_box h.zero h.zero
    · exact h.in_box (h.next hn) (h.next hi)
    · exact h.in_box (h.next hn) hi
  have run : Running M P y s := by
    refine ⟨ins (.inl ⟨rfl,rfl⟩),?_⟩
    rintro n i _ j hn hi e rfl v
    have a : RankAt M P y n i := by
      rcases out e with ⟨rfl,rfl⟩|⟨_,_,hn',hi',p,rfl,w⟩
      · exact rankZero M P y
      · exact p.step hn' hi' w
    exact ins (.inr ⟨n,i,hn,hi,a,rfl,v⟩)
  exact out (r s run)

theorem ZF.rankPrev (h : ZF M) (r : RankAt M P y (M.succ n) i) :
    ∃ j, M.mem j M.omega ∧ RankAt M P y n j ∧ Tick M P y n j i := by
  rcases h.rankCases r with ⟨e,_⟩|⟨m,j,_,hj,rj,e,w⟩
  · exact (h.succNe n e).elim
  obtain rfl := h.succInj e
  exact ⟨j,hj,rj,w⟩

theorem Near.fork (e : Near M y (M.succ n) z) (h : ZF M) (u : Fork M P y n) :
    Fork M P z n := by
  obtain ⟨w,hw,yw,b⟩ := u
  exact ⟨w,hw,(e.rev.cut (fun _ a => h.succMem.mpr (.inl a))).chain yw,
    fun c => b ((e n (h.succMem.mpr (.inr rfl))).trans c)⟩

/-- Reading the rank below n needs exactly the first n bits of the point. -/
theorem ZF.rankAgree (h : ZF M) (hn : M.mem n M.omega) (r : RankAt M P y n i)
    (s : RankAt M P z n j) (e : Near M y n z) : i = j ∧ M.mem i (M.succ n) := by
  let T := fun n => Near M y n z → ∀ i j, RankAt M P y n i → RankAt M P z n j →
    i = j ∧ ∃ k, k = M.succ n ∧ M.mem i k
  have d : D1 M T := by
    intro C n hn
    unfold T
    refine Ctx.imp (nearDef M _ _ _ _ (C.const _) hn (C.const _)) ?_
    apply Ctx.all
    apply Ctx.all
    have v := Ctx.lift (Ctx.lift hn)
    have a := Ctx.lift C.head
    have b := C.next.head
    refine Ctx.imp (h.rankDef _ _ _ _ _ (Ctx.const _ _) v a)
      (Ctx.imp (h.rankDef _ _ _ _ _ (Ctx.const _ _) v b) (Ctx.conj (Ctx.eq a b) ?_))
    apply Ctx.ex
    exact Ctx.conj (h.succDef _ _ _ (Ctx.lift v) C.next.next.head)
      (Ctx.mem (Ctx.lift a) C.next.next.head)
  have base : T M.empty := by
    intro _ i j ri rj
    have v {x y} (f : RankAt M P y M.empty x) : x = M.empty := by
      rcases h.rankCases f with ⟨_,t⟩|⟨_,_,_,_,_,t,_⟩
      · exact t
      · exact (h.succNe _ t.symm).elim
    exact ⟨(v ri).trans (v rj).symm,_,rfl,h.succMem.mpr (.inr (v ri))⟩
  have step (m) (hm : M.mem m M.omega) (ih : T m) : T (M.succ m) := by
    intro yz i j ri rj
    obtain ⟨a,_,ra,ta⟩ := h.rankPrev ri
    obtain ⟨b,_,rb,tb⟩ := h.rankPrev rj
    obtain ⟨rfl,_,rfl,le⟩ := ih (yz.cut (fun _ v => h.succMem.mpr (.inl v))) a b ra rb
    refine ⟨?_,_,rfl,?_⟩
    · rcases ta with ⟨f,rfl⟩|⟨f,rfl⟩ <;> rcases tb with ⟨g,rfl⟩|⟨g,rfl⟩
      · rfl
      · exact (g (yz.fork h f)).elim
      · exact (f (yz.rev.fork h g)).elim
      · rfl
    · rcases ta with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact h.succMem.mpr (h.succLe (h.next hm) le).symm
      · exact h.succMem.mpr (.inl le)
  obtain ⟨eq,_,rfl,le⟩ := h.induct d base step n hn e i j r s
  exact ⟨eq,le⟩

theorem RankAt.transport (r : RankAt M P y n i) (h : ZF M) (hn : M.mem n M.omega)
    (e : Near M y n z) : RankAt M P z n i := by
  obtain ⟨_,_,t⟩ := h.rankTotal P z hn
  rw [(h.rankAgree hn r t e).1]
  exact t

end IU621
