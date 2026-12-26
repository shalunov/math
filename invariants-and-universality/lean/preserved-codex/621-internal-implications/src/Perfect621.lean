import Decode621
open IU16410
namespace IU621
universe u

structure Homeo (M : Sets.{u}) (P f : M.obj) : Prop where
  map : M.Map f (Cantor M) P
  inj : M.InjOn f (Cantor M)
  onto : M.Onto f (Cantor M) P
  forward : ∀ x a n, M.mem x (Cantor M) → M.mem a (Cantor M) → M.mem n M.omega →
    Near M x n a → Near M (M.app f x) n (M.app f a)
  backward : ∀ x i, M.mem x (Cantor M) → M.mem i M.omega → ∃ n, M.mem n M.omega ∧
    ∀ a, M.mem a (Cantor M) → Near M (M.app f x) n (M.app f a) → Near M x i a

variable {M : Sets.{u}} {P x y z a b i j n m k : M.obj}

theorem ZF.tillFork (h : ZF M) (hn : M.mem n M.omega) (hi : M.mem i M.omega)
    (r : RankAt M P y n i) (hm : M.mem m M.omega) (nm : ¬ M.mem m n)
    (no : ∀ l, M.mem l m → ¬ M.mem l n → ¬ Fork M P y l) : RankAt M P y m i := by
  let T := fun l => ¬ M.mem l n → (l = m ∨ M.mem l m) → RankAt M P y l i
  have d : D1 M T := by
    intro C l hl
    exact Ctx.imp (Ctx.neg (Ctx.mem hl (C.const _)))
      (Ctx.imp (Ctx.disj (Ctx.eq hl (C.const _)) (Ctx.mem hl (C.const _)))
        (h.rankDef _ _ _ _ _ (C.const _) hl (C.const _)))
  have base : T M.empty := by
    intro en _
    rcases h.omegaOrd.2.2 _ _ h.zero hn with e|e|e
    · rw [e]
      exact r
    · exact (en e).elim
    · exact (h.empty _ e).elim
  have step (l) (hl : M.mem l M.omega) (ih : T l) : T (M.succ l) := by
    intro ln lm
    by_cases eq : M.succ l = n
    · rw [eq]
      exact r
    have nn : ¬ M.mem l n := fun e => (h.succLe hn e).elim eq ln
    have self : M.mem l (M.succ l) := h.succMem.mpr (.inr rfl)
    have v : M.mem l m := lm.elim (fun e => e ▸ self) (fun e => h.natTrans hm _ e _ self)
    exact (ih nn (.inr v)).step hl hi (.inr ⟨no l v nn,rfl⟩)
  exact h.induct d base step m hm nm (.inl rfl)

theorem ZF.nextFork (h : ZF M) (pp : Perfect M P) (hy : M.mem y P)
    (hn : M.mem n M.omega) (hi : M.mem i M.omega) (r : RankAt M P y n i) :
    ∃ j, M.mem j M.omega ∧ RankAt M P y j i ∧ Fork M P y j := by
  obtain ⟨z,hz,yz,ne⟩ := pp.2.2.2 _ hy _ hn
  obtain ⟨j,hj,e,b⟩ := h.firstDifference
    (fun s => ne (h.realExt (pp.1 _ hy) (pp.1 _ hz) s)) h.omegaOrd
  have d : D1 M (fun k => ¬ M.mem k n ∧ Fork M P y k) :=
    fun C _ hk => Ctx.conj (Ctx.neg (Ctx.mem hk (C.const _)))
      (forkDef _ _ _ _ _ (C.const _) hk)
  obtain ⟨s,hs⟩ := h.sep M.omega d
  have js := (hs j).mpr ⟨hj,fun v => b (yz _ v),z,hz,e,b⟩
  obtain ⟨m,ms,least⟩ := h.minOrd h.omegaOrd (fun _ t => ((hs _).mp t).1) ⟨_,js⟩
  obtain ⟨hm,mn,f⟩ := (hs m).mp ms
  refine ⟨m,hm,h.tillFork hn hi r hm mn ?_,f⟩
  intro l lm ln fl
  rcases least _ ((hs l).mpr ⟨h.omegaTrans _ hm _ lm,ln,fl⟩) with u|u
  · exact h.irrefl _ (u ▸ lm)
  · exact h.asym lm u

theorem ZF.hitRank (h : ZF M) (pp : Perfect M P) (hy : M.mem y P)
    (hi : M.mem i M.omega) : ∃ n, M.mem n M.omega ∧ RankAt M P y n i := by
  have d : D1 M (fun i => ∃ n, M.mem n M.omega ∧ RankAt M P y n i) := by
    intro C i v
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (h.rankDef _ _ _ _ _ (Ctx.const _ _) C.head (Ctx.lift v))
  apply h.induct d ⟨_,h.zero,rankZero _ _ _⟩ _ i hi
  rintro j hj ⟨n,hn,r⟩
  obtain ⟨m,hm,s,f⟩ := h.nextFork pp hy hn hj r
  exact ⟨_,h.next hm,s.step hm hj (.inl ⟨f,rfl⟩)⟩

theorem Decodes.reverse (d : Decodes M P x y) (e : Decodes M P a z)
    (h : ZF M) (hn : M.mem n M.omega) (r : RankAt M P y n i) (u : Near M y n z) :
    Near M x i a := by
  let T := fun n => Near M y n z → ∀ j, RankAt M P y n j → Near M x j a
  have dt : D1 M T := by
    intro C n v
    unfold T
    refine Ctx.imp (nearDef _ _ _ _ _ (C.const _) v (C.const _)) ?_
    apply Ctx.all
    exact Ctx.imp (h.rankDef _ _ _ _ _ (Ctx.const _ _) (Ctx.lift v) C.head)
      (nearDef _ _ _ _ _ (Ctx.const _ _) C.head (Ctx.const _ _))
  have base : T M.empty := by
    intro _ j rj
    rw [(h.rankAgree h.zero rj (rankZero M P y) (nearSelf _ _ _)).1]
    exact fun k hk => (h.empty _ hk).elim
  have step (n) (hn : M.mem n M.omega) (ih : T n) : T (M.succ n) := by
    intro yz j rj
    obtain ⟨k,_,rk,tick⟩ := h.rankPrev rj
    have prev := yz.cut (m := n) (fun _ p => h.succMem.mpr (.inl p))
    have lower := ih prev k rk
    rcases tick with ⟨f,rfl⟩|⟨_,rfl⟩
    · intro l hl
      rcases h.succMem.mp hl with g|rfl
      · exact lower _ g
      · exact (d n hn f _ rk).symm.trans ((yz n (h.succMem.mpr (.inr rfl))).trans
          (e n hn (yz.fork h f) _ (rk.transport h hn prev)))
    · exact lower
  exact h.induct dt base step n hn u i r

theorem ZF.encode (h : ZF M) (P y : M.obj) :
    ∃ x, M.mem x (Cantor M) ∧ Decodes M P x y := by
  let T := fun i => ∃ n, M.mem n M.omega ∧ RankAt M P y n i ∧ Fork M P y n ∧ M.mem n y
  have dt : D1 M T := by
    intro C i hi
    unfold T
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (Ctx.conj (h.rankDef _ _ _ _ _ (Ctx.const _ _) C.head (Ctx.lift hi))
        (Ctx.conj (forkDef _ _ _ _ _ (Ctx.const _ _) C.head)
          (Ctx.mem C.head (Ctx.const _ _))))
  obtain ⟨x,hx⟩ := h.sep M.omega dt
  have mono {n m i} (hn : M.mem n M.omega) (hm : M.mem m M.omega)
      (r : RankAt M P y n i) (f : Fork M P y n) (nm : M.mem n m)
      (s : RankAt M P y m i) : False := by
    let U := fun l => M.mem n l → ∀ j, RankAt M P y l j → M.mem i j
    have du : D1 M U := by
      intro C l hl
      unfold U
      refine Ctx.imp (Ctx.mem (C.const _) hl) ?_
      apply Ctx.all
      exact Ctx.imp (h.rankDef _ _ _ _ _ (Ctx.const _ _) (Ctx.lift hl) C.head)
        (Ctx.mem (Ctx.const _ _) C.head)
    have step (l) (hl : M.mem l M.omega) (ih : U l) : U (M.succ l) := by
      intro nl j rj
      obtain ⟨k,_,rk,t⟩ := h.rankPrev rj
      rcases h.succMem.mp nl with g|rfl
      · have v := ih g k rk
        rcases t with ⟨_,rfl⟩|⟨_,rfl⟩
        · exact h.succMem.mpr (.inl v)
        · exact v
      · have eq := (h.rankAgree hn r rk (nearSelf _ _ _)).1
        rcases t with ⟨_,rfl⟩|⟨no,_⟩
        · exact h.succMem.mpr (.inr eq)
        · exact (no f).elim
    exact h.irrefl i (h.induct du (fun e => (h.empty _ e).elim) step m hm nm i s)
  refine ⟨x,(h.power _ _).mpr (fun _ e => ((hx _).mp e).1),?_⟩
  intro n hn f i r
  have hi := h.omegaTrans _ (h.next hn) _ (h.rankAgree hn r r (nearSelf _ _ _)).2
  refine ⟨fun ny => (hx _).mpr ⟨hi,n,hn,r,f,ny⟩,?_⟩
  intro ix
  obtain ⟨_,m,hm,s,g,my⟩ := (hx _).mp ix
  rcases h.omegaOrd.2.2 _ _ hn hm with rfl|e|e
  · exact my
  · exact (mono hn hm r f e s).elim
  · exact (mono hm hn s g e r).elim

theorem ZF.perfectHomeo (h : ZF M) (pp : Perfect M P) :
    ∃ f, Homeo M P f ∧ ∀ x, M.mem x (Cantor M) → Decodes M P x (M.app f x) := by
  have one {x y z} (hy : M.mem y P) (hz : M.mem z P)
      (d : Decodes M P x y) (e : Decodes M P x z) : y = z := by
    apply h.realExt (pp.1 _ hy) (pp.1 _ hz)
    intro i hi
    have hn := h.next hi
    exact (Fits.cut d (h.omegaTrans _ hn)).close (Fits.cut e (h.omegaTrans _ hn))
      h hy hz hn (nearSelf _ _ _) i (h.succMem.mpr (.inr rfl))
  obtain ⟨f,mf,d⟩ := h.graph (Cantor M) P (h.decodeDef P) (by
    intro x _
    obtain ⟨y,hy,e⟩ := h.decode pp x
    exact ⟨y,hy,e,fun _ hz v => one hz hy v e⟩)
  have back (x i) (hx : M.mem x (Cantor M)) (hi : M.mem i M.omega) :
      ∃ n, M.mem n M.omega ∧ ∀ a, M.mem a (Cantor M) →
        Near M (M.app f x) n (M.app f a) → Near M x i a := by
    obtain ⟨n,hn,r⟩ := h.hitRank pp (mf.2 _ hx).1 hi
    exact ⟨n,hn,fun a ha => (d _ hx).reverse (d _ ha) h hn r⟩
  refine ⟨f,⟨mf,?_,?_,?_,back⟩,d⟩
  · intro x a hx ha eq
    apply h.realExt hx ha
    intro i hi
    obtain ⟨n,_,v⟩ := back x _ hx (h.next hi)
    exact v _ ha (by rw [eq]; exact nearSelf _ _ _) i (h.succMem.mpr (.inr rfl))
  · intro y hy
    obtain ⟨x,hx,ex⟩ := h.encode P y
    exact ⟨x,hx,one (mf.2 _ hx).1 hy (d x hx) ex⟩
  · intro x a n hx ha hn v
    exact (Fits.cut (d _ hx) (h.omegaTrans _ hn)).close (Fits.cut (d _ ha) (h.omegaTrans _ hn))
      h (mf.2 _ hx).1 (mf.2 _ ha).1 hn v

end IU621
