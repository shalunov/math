import Category621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {k E P R r x y z n m i F a b j t u' : M.obj}

theorem ZF.natTrans (h : ZF M) (hn : M.mem n M.omega) : M.isTrans n := by
  have d : D1 M M.isTrans := by
    intro C t ht
    unfold Sets.isTrans Sets.sub
    apply Ctx.all
    refine Ctx.imp (Ctx.mem C.head (Ctx.lift ht)) ?_
    apply Ctx.all
    exact Ctx.imp (Ctx.mem C.next.head (Ctx.lift C.head))
      (Ctx.mem C.next.head (Ctx.lift (Ctx.lift ht)))
  apply h.induct d _ _ _ hn
  · exact fun x hx => (h.empty x hx).elim
  · intro m _ ih x hx y hy
    apply h.succMem.mpr
    exact .inl ((h.succMem.mp hx).elim (fun e => ih _ e _ hy) (fun e => e ▸ hy))

theorem ZF.succLe (h : ZF M) (hn : M.mem n M.omega) (hm : M.mem m n) :
    M.succ m = n ∨ M.mem (M.succ m) n := by
  have d : D1 M (fun n => M.mem m n → M.succ m = n ∨ M.mem (M.succ m) n) := by
    intro C x hx
    exact Ctx.imp (Ctx.mem (C.const _) hx)
      (Ctx.disj (Ctx.eq (C.const _) hx) (Ctx.mem (C.const _) hx))
  apply h.induct d _ _ _ hn hm
  · exact fun e => (h.empty m e).elim
  · intro a _ ih e
    rcases h.succMem.mp e with f|rfl
    · exact .inr (h.succMem.mpr (ih f).symm)
    · exact .inl rfl

theorem ZF.omegaOrd (h : ZF M) : M.Ordinal M.omega := by
  refine ⟨h.omegaTrans,fun _ hn => h.natTrans hn,?_⟩
  intro x y hx hy
  have d : D1 M (fun n => n = y ∨ M.mem n y ∨ M.mem y n) := by
    intro C n hn
    exact Ctx.disj (Ctx.eq hn (C.const _))
      (Ctx.disj (Ctx.mem hn (C.const _)) (Ctx.mem (C.const _) hn))
  have base : M.empty = y ∨ M.mem M.empty y := by
    have e : D1 M (fun v => M.empty = v ∨ M.mem M.empty v) :=
      fun C _ hv => Ctx.disj (Ctx.eq (C.const _) hv) (Ctx.mem (C.const _) hv)
    exact h.induct e (.inl rfl) (fun _ _ ih => .inr (h.succMem.mpr ih.symm)) _ hy
  apply h.induct d (base.imp_right Or.inl) _ _ hx
  intro a _ ih
  rcases ih with rfl|e|e
  · exact .inr (.inr (h.succMem.mpr (.inr rfl)))
  · exact (h.succLe hy e).imp_right Or.inl
  · exact .inr (.inr (h.succMem.mpr (.inl e)))

theorem ZF.upper (h : ZF M) (hn : M.mem n M.omega) (hm : M.mem m M.omega) :
    ∃ k, M.mem k M.omega ∧ M.sub n k ∧ M.sub m k := by
  rcases h.omegaOrd.2.2 _ _ hn hm with rfl|e|e
  · exact ⟨_,hn,fun _ x => x,fun _ x => x⟩
  · exact ⟨_,hm,h.natTrans hm _ e,fun _ x => x⟩
  · exact ⟨_,hn,fun _ x => x,h.natTrans hn _ e⟩

theorem Near.cut (g : Near M x n y) (sub : M.sub m n) : Near M x m y :=
  fun _ hj => g _ (sub _ hj)

theorem Near.chain (g : Near M x n y) (e : Near M y n z) : Near M x n z :=
  fun _ hj => (g _ hj).trans (e _ hj)

theorem Near.rev (g : Near M x n y) : Near M y n x :=
  fun _ hj => (g _ hj).symm

/-- Refine inside two prescribed dense open sets simultaneously. -/
theorem ZF.refine (h : ZF M) {U V : M.obj}
    (du : DenseOpen M P U) (dv : DenseOpen M P V)
    (hx : M.mem x P) (hn : M.mem n M.omega) :
    ∃ a m, M.mem a P ∧ M.mem m M.omega ∧ M.sub n m ∧ Near M x n a ∧
      ∀ z, M.mem z P → Near M a m z → M.mem z U ∧ M.mem z V := by
  obtain ⟨y,hy,xy⟩ := du.2.2 x hx n hn
  obtain ⟨l,hl,op⟩ := du.2.1 y hy
  obtain ⟨k,hk,nk,lk⟩ := h.upper hn hl
  obtain ⟨a,ha,ya⟩ := dv.2.2 y (du.1 _ hy) k hk
  obtain ⟨r,hr,op'⟩ := dv.2.1 a ha
  obtain ⟨m,hm,km,rm⟩ := h.upper hk hr
  refine ⟨a,m,dv.1 _ ha,hm,fun _ e => km _ (nk _ e),xy.chain (ya.cut nk),?_⟩
  intro z hz az
  exact ⟨op _ hz ((ya.chain (az.cut km)).cut lk),op' _ hz (az.cut rm)⟩

def Tail (M : Sets.{u}) (i x y : M.obj) : Prop :=
  ∀ l, M.mem l M.omega → ¬ M.mem l i → (M.mem l x ↔ M.mem l y)

def Miss (M : Sets.{u}) (f i x : M.obj) : Prop :=
  ∃ v, M.atPair f i v ∧ ¬ M.mem x v

def Exception (M : Sets.{u}) (f g i x y : M.obj) : Prop :=
  (Miss M f i x ∨ Miss M g i x) ∨ (Miss M f i y ∨ Miss M g i y) ∨ Tail M i x y

theorem ZF.miss (h : ZF M) (f : M.obj) : D2 M (Miss M f) := by
  intro C i x hi hx
  unfold Miss
  apply Ctx.ex
  exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift hi) C.head)
    (Ctx.neg (Ctx.mem (Ctx.lift hx) C.head))

theorem ZF.exception (h : ZF M) (f g : M.obj) : D3 M (Exception M f g) := by
  intro C i x y hi hx hy
  unfold Exception Tail
  refine Ctx.disj (Ctx.disj (h.miss f _ _ _ hi hx) (h.miss g _ _ _ hi hx))
    (Ctx.disj (Ctx.disj (h.miss f _ _ _ hi hy) (h.miss g _ _ _ hi hy)) ?_)
  apply Ctx.all
  exact Ctx.imp (Ctx.mem C.head (Ctx.const _ _))
    (Ctx.imp (Ctx.neg (Ctx.mem C.head (Ctx.lift hi)))
      (Ctx.iff (Ctx.mem C.head (Ctx.lift hx)) (Ctx.mem C.head (Ctx.lift hy))))

theorem ZF.separateTail (h : ZF M) {x : M.obj}
    (hy : M.mem y (Cantor M)) (hn : M.mem n M.omega) (hi : M.mem i M.omega) :
    ∃ b m, M.mem b (Cantor M) ∧ M.mem m M.omega ∧ M.sub n m ∧ Near M y n b ∧
      ∀ c d, Near M x m c → Near M b m d → ¬ Tail M i c d := by
  obtain ⟨k,hk,nk,ik⟩ := h.upper hn hi
  have dp : D1 M (fun j => (j = k ∧ ¬ M.mem j x) ∨ (¬ j = k ∧ M.mem j y)) := by
    intro C j hj
    have e := Ctx.eq hj (C.const k)
    exact Ctx.disj (Ctx.conj e (Ctx.neg (Ctx.mem hj (C.const _))))
      (Ctx.conj (Ctx.neg e) (Ctx.mem hj (C.const _)))
  obtain ⟨b,hb⟩ := h.sep M.omega dp
  refine ⟨b,_,(h.power _ _).mpr (fun _ e => ((hb _).mp e).1),h.next hk,
    fun _ e => h.succMem.mpr (.inl (nk _ e)),?_,?_⟩
  · intro j hj
    have ne : j ≠ k := fun e => h.irrefl k (e ▸ nk _ hj)
    exact ⟨fun jy => (hb j).mpr ⟨(h.power _ _).mp hy _ jy,.inr ⟨ne,jy⟩⟩,
      fun jb => (((hb _).mp jb).2.resolve_left (fun e => ne e.1)).2⟩
  · intro c d xc bd tail
    have ks : M.mem k (M.succ k) := h.succMem.mpr (.inr rfl)
    have e := (xc _ ks).trans ((tail k hk (fun r => h.irrefl k (ik _ r))).trans
      (bd _ ks).symm)
    have ne : ¬ M.mem k x := fun ikx =>
      (((hb _).mp (e.mp ikx)).2.resolve_right (fun v => v.1 rfl)).2 ikx
    exact ne (e.mpr ((hb _).mpr ⟨hk,.inl ⟨rfl,ne⟩⟩))


theorem ZF.relations (h : ZF M) (a b : M.obj) {D : M.obj → M.obj → M.obj → Prop}
    (dd : D3 M D) :
    ∃ F, M.Map F a (M.power (box M b b)) ∧ ∀ i, M.mem i a → ∀ x y,
      M.mem x b → M.mem y b → (M.atPair (M.app F i) x y ↔ D i x y) := by
  let T := fun i t => ∃ x y, t = M.ordered x y ∧ D i x y
  have dt : D2 M T := by
    intro C i t hi ht
    unfold T
    apply Ctx.ex
    apply Ctx.ex
    have x := Ctx.lift C.head
    have y := C.next.head
    exact Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift ht)) x y)
      (dd _ _ _ _ (Ctx.lift (Ctx.lift hi)) x y)
  let L := fun i u => ∀ t, M.mem t u ↔ M.mem t (box M b b) ∧ T i t
  have dl : D2 M L := by
    intro C i v hi hv
    unfold L
    apply Ctx.all
    exact Ctx.iff (Ctx.mem C.head (Ctx.lift hv)) (Ctx.conj (Ctx.mem C.head (Ctx.const _ _))
      (dt _ _ _ (Ctx.lift hi) C.head))
  obtain ⟨F,mf,ev⟩ := h.graph a (M.power (box M b b)) dl (by
    intro i _
    obtain ⟨v,cut⟩ := h.sep (box M b b) (P := T i) (fun C _ ht => dt _ _ _ (C.const i) ht)
    exact ⟨v,(h.power _ _).mpr (fun _ e => ((cut _).mp e).1),cut,
      fun _ _ e => h.ext _ _ (fun t => (e t).trans (cut t).symm)⟩)
  refine ⟨F,mf,?_⟩
  intro i hi x y hx hy
  refine (ev i hi _).trans ⟨?_,fun e => ⟨h.in_box hx hy,x,y,rfl,e⟩⟩
  rintro ⟨_,_,_,eq,e⟩
  obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
  exact e

theorem DenseSequence.noMiss (t' : DenseSequence M t) (h : ZF M)
    (mem : M.mem x (M.app t i)) : ¬ Miss M t i x := by
  rintro ⟨_,e,ne⟩
  exact ne ((h.map_eval t'.1 e).2 ▸ mem)

theorem ZF.exceptionsNowhere (h : ZF M) (ht : DenseSequence M t)
    (hu : DenseSequence M u') (hi : M.mem i M.omega)
    (defn : ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
      (M.atPair R x y ↔ Exception M t u' i x y)) :
    Nowhere M (Cantor M) R := by
  intro x y n hx hy hn
  obtain ⟨a,l,ha,hl,nl,xa,ea⟩ := h.refine (ht.2 _ hi) (hu.2 _ hi) hx hn
  obtain ⟨b,k,hb,hk,nk,yb,eb⟩ := h.refine (ht.2 _ hi) (hu.2 _ hi) hy hn
  obtain ⟨r,hr,lr,kr⟩ := h.upper hl hk
  obtain ⟨b',m,hb',hm,rm,bb',apart⟩ := h.separateTail (x := a) hb hr hi
  have nr : M.sub n r := fun _ e => kr _ (nk _ e)
  refine ⟨a,b',m,ha,hb',hm,fun _ e => rm _ (nr _ e),xa,yb.chain (bb'.cut nr),?_⟩
  intro c d hc hd ac bd e
  obtain ⟨tc,uc⟩ := ea c hc ((ac.cut rm).cut lr)
  obtain ⟨td,ud⟩ := eb d hd ((bb'.chain (bd.cut rm)).cut kr)
  rcases (defn _ _ hc hd).mp e with (e|e)|(e|e)|e
  · exact ht.noMiss h tc e
  · exact hu.noMiss h uc e
  · exact ht.noMiss h td e
  · exact hu.noMiss h ud e
  · exact apart _ _ ac bd e

/-- Two generic points outside a common eventual-equality class. Only
one internal cover is used. Its nth term also excludes tail agreement. -/
theorem Mycielski.baire (myc : Mycielski M) (h : ZF M) : BairePairs M := by
  intro t u ht hu
  obtain ⟨F,mf,rule⟩ := h.relations M.omega (Cantor M) (h.exception t u)
  have cover : Cover M (Cantor M) F :=
    ⟨mf,fun i hi => h.exceptionsNowhere ht hu hi (rule i hi)⟩
  obtain ⟨x,j,hx,_,c,cross,_⟩ := myc _ F h.perfect cover M.empty M.empty M.empty
    h.emptyReal h.emptyReal h.zero
  let y := M.app j M.empty
  have hy : M.mem y (Cantor M) := (c.1.2 _ h.emptyReal).1
  have ok (i) (hi : M.mem i M.omega) : ¬ Exception M t u i x y :=
    fun e => (cross _ h.emptyReal).2 i hi ((rule i hi x y hx hy).mpr e)
  refine ⟨x,y,hx,hy,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact Classical.byContradiction fun ne => ok i hi (.inl (.inl ⟨_,(ht.1.2 _ hi).2,ne⟩))
  · intro i hi
    exact Classical.byContradiction fun ne => ok i hi (.inr (.inl (.inl ⟨_,(ht.1.2 _ hi).2,ne⟩)))
  · intro i hi
    exact Classical.byContradiction fun ne => ok i hi (.inl (.inr ⟨_,(hu.1.2 _ hi).2,ne⟩))
  · intro i hi
    exact Classical.byContradiction fun ne => ok i hi (.inr (.inl (.inr ⟨_,(hu.1.2 _ hi).2,ne⟩)))
  · rintro ⟨i,hi,tail⟩
    exact ok i hi (.inr (.inr tail))

end IU621
