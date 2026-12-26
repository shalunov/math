import Natural621

open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {a b x y z i j n m : M.obj}

/-- Functionality, injectivity and disjoint even/odd ranges are one induction. -/
theorem ZF.twiceCompare (h : ZF M) (hi : M.mem i M.omega)
    (t : Twice M i y) (u : Twice M j z) : (i = j ↔ y = z) ∧ y ≠ M.succ z := by
  let P := fun i => ∀ y, Twice M i y → ∀ j z, Twice M j z →
    (i = j ↔ y = z) ∧ y ≠ M.succ z
  have dp : D1 M P := by
    intro C r hr
    unfold P
    apply Ctx.all
    refine Ctx.imp (h.twiceDef _ _ _ (Ctx.lift hr) C.head) ?_
    apply Ctx.all
    apply Ctx.all
    have a := Ctx.lift (Ctx.lift (Ctx.lift hr))
    have b := Ctx.lift (Ctx.lift C.head)
    have c := Ctx.lift C.next.head
    have d := C.next.next.head
    exact Ctx.imp (h.twiceDef _ _ _ c d) (Ctx.conj
      (Ctx.iff (Ctx.eq a c) (Ctx.eq b d)) (Ctx.neg (h.succDef _ _ _ d b)))
  have base : P M.empty := by
    intro y ty j z tz
    rcases h.twiceCases ty with ⟨_,rfl⟩ | ⟨_,_,_,e,_⟩
    · refine ⟨?_,(h.succNe _).symm⟩
      rcases h.twiceCases tz with ⟨rfl,rfl⟩|⟨_,_,_,rfl,rfl⟩
      · exact Iff.rfl
      · exact ⟨fun e => ((h.succNe _) e.symm).elim,fun e => ((h.succNe _) e.symm).elim⟩
    · exact ((h.succNe _) e.symm).elim
  have step (n) (_ : M.mem n M.omega) (ih : P n) : P (M.succ n) := by
    intro y ty j z tz
    rcases h.twiceCases ty with ⟨e,_⟩ | ⟨m,v,tv,e,rfl⟩
    · exact (h.succNe n e).elim
    have em := h.succInj e
    subst m
    rcases h.twiceCases tz with ⟨rfl,rfl⟩ | ⟨j,w,tw,rfl,rfl⟩
    · exact ⟨⟨fun e => (h.succNe _ e).elim,fun e => (h.succNe _ e).elim⟩,
        fun e => h.succNe _ (h.succInj e)⟩
    · obtain ⟨same,diff⟩ := ih _ tv _ _ tw
      exact ⟨⟨fun e => congrArg M.succ (congrArg M.succ (same.mp (h.succInj e))),
        fun e => congrArg M.succ (same.mpr (h.succInj (h.succInj e)))⟩,
        fun e => diff (h.succInj (h.succInj e))⟩
  exact h.induct dp base step _ hi y t j z u

theorem ZF.countableJoin (h : ZF M) (ca : M.AtMost a M.omega)
    (cb : M.AtMost b M.omega) : M.AtMost (join M a b) M.omega := by
  obtain ⟨f,hf,fi⟩ := ca
  obtain ⟨g,hg,gi⟩ := cb
  let R := fun x y => (∃ i, M.atPair f x i ∧ Twice M i y) ∨
    (¬ M.mem x a ∧ ∃ i z, M.atPair g x i ∧ Twice M i z ∧ y = M.succ z)
  have dr : D2 M R := by
    intro C x y hx hy
    unfold R
    apply Ctx.disj
    · apply Ctx.ex
      exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift hx) C.head)
        (h.twiceDef _ _ _ C.head (Ctx.lift hy))
    · refine Ctx.conj (Ctx.neg (Ctx.mem hx (C.const _))) ?_
      apply Ctx.ex
      apply Ctx.ex
      have i := Ctx.lift C.head
      have z := C.next.head
      exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift hx)) i)
        (Ctx.conj (h.twiceDef _ _ _ i z) (h.succDef _ _ _ z (Ctx.lift (Ctx.lift hy))))
  have unique (x) (hx : M.mem x (join M a b)) :
      ∃ y, M.mem y M.omega ∧ R x y ∧ ∀ z, M.mem z M.omega → R x z → z = y := by
    by_cases e : M.mem x a
    · obtain ⟨hi,ex⟩ := hf.2 _ e
      obtain ⟨y,hy,ty⟩ := h.twiceTotal _ hi
      refine ⟨y,hy,.inl ⟨_,ex,ty⟩,?_⟩
      rintro z _ (⟨i,ei,tz⟩|⟨ne,_⟩)
      · exact ((h.twiceCompare hi ty tz).1.mp (h.map_eval hf ei).2).symm
      · exact (ne e).elim
    · obtain ⟨hi,ex⟩ := hg.2 _ ((h.join_mem.mp hx).resolve_left e)
      obtain ⟨y,hy,ty⟩ := h.twiceTotal _ hi
      refine ⟨_,h.next hy,.inr ⟨e,_,y,ex,ty,rfl⟩,?_⟩
      rintro z _ (⟨_,ei,_⟩|⟨_,i,v,ei,tv,rfl⟩)
      · exact (e (h.map_eval hf ei).1).elim
      · exact congrArg M.succ ((h.twiceCompare hi ty tv).1.mp (h.map_eval hg ei).2).symm
  obtain ⟨u,mu,rule⟩ := h.graph _ _ dr unique
  have band {f a x i} (mf : M.Map f a M.omega) (ex : M.atPair f x i) : M.mem i M.omega := by
    obtain ⟨hx,rfl⟩ := h.map_eval mf ex
    exact (mf.2 _ hx).1
  have inject {f a x z i j} (mf : M.Map f a M.omega) (inj : M.InjOn f a)
      (ex : M.atPair f x i) (ez : M.atPair f z j) (e : i = j) : x = z := by
    obtain ⟨hx,eqx⟩ := h.map_eval mf ex
    obtain ⟨hz,eqz⟩ := h.map_eval mf ez
    exact inj _ _ hx hz (eqx.trans (e.trans eqz.symm))
  refine ⟨u,mu,?_⟩
  intro x z hx hz e
  rcases rule x hx with ⟨i,ex,tx⟩|⟨_,i,v,ex,tx,ux⟩ <;>
    rcases rule z hz with ⟨j,ez,tz⟩|⟨_,j,w,ez,tz,uz⟩
  · exact inject hf fi ex ez ((h.twiceCompare (band hf ex) tx tz).1.mpr e)
  · exact ((h.twiceCompare (band hf ex) tx tz).2 (e.trans uz)).elim
  · exact ((h.twiceCompare (band hf ez) tz tx).2 (e.symm.trans ux)).elim
  · exact inject hg gi ex ez ((h.twiceCompare (band hg ex) tx tz).1.mpr
      (h.succInj (ux.symm.trans (e.trans uz))))

theorem ZF.countableSub (h : ZF M) (sub : M.sub a b) (c : M.AtMost b M.omega) :
    M.AtMost a M.omega := by
  obtain ⟨f,hf,fi⟩ := c
  have dr : D2 M (M.atPair f) := fun C _ _ hx hy => Ctx.edge h (C.const _) hx hy
  obtain ⟨g,hg,ev⟩ := h.graph a M.omega dr (by
    intro x hx
    obtain ⟨hy,p⟩ := hf.2 _ (sub x hx)
    exact ⟨_,hy,p,fun _ _ e => (h.map_eval hf e).2.symm⟩)
  exact ⟨g,hg,fun _ _ hx hy e => fi _ _ (sub _ hx) (sub _ hy)
    ((h.map_eval hf (ev _ hx)).2.trans (e.trans (h.map_eval hf (ev _ hy)).2.symm))⟩

def TC (M : Sets.{u}) (a t : M.obj) : Prop :=
  M.isTrans t ∧ M.mem a t ∧ ∀ b, M.isTrans b → M.mem a b → M.sub t b

def HC (M : Sets.{u}) (a : M.obj) : Prop := ∃ t, TC M a t ∧ M.AtMost t M.omega

theorem ZF.hc (h : ZF M) (sub : M.sub a (Cantor M)) (c : M.AtMost a M.omega) :
    HC M a := by
  have countω : M.AtMost M.omega M.omega := by
    have dr : D2 M (fun x y => x = y) := fun _ _ _ hx hy => Ctx.eq hx hy
    obtain ⟨f,hf,ev⟩ := h.graph M.omega M.omega dr
      (fun x hx => ⟨x,hx,rfl,fun _ _ e => e.symm⟩)
    exact ⟨f,hf,fun _ _ hx hy e => (ev _ hx).trans (e.trans (ev _ hy).symm)⟩
  have one : M.AtMost (M.singleton a) M.omega := by
    have dr : D2 M (fun _ y => y = M.empty) := fun C _ _ _ hy => Ctx.eq hy (C.const _)
    obtain ⟨f,hf,_⟩ := h.graph (M.singleton a) M.omega dr
      (fun _ _ => ⟨_,h.zero,rfl,fun _ _ e => e⟩)
    exact ⟨f,hf,fun x y hx hy _ => ((h.single a x).mp hx).trans ((h.single a y).mp hy).symm⟩
  let Y := join M (M.singleton a) (join M a M.omega)
  have bound := h.countableJoin one (h.countableJoin c countω)
  have tr : M.isTrans Y := by
    intro x hx z hz
    apply h.join_mem.mpr
    apply Or.inr
    apply h.join_mem.mpr
    rcases h.join_mem.mp hx with e|e
    · exact .inl ((h.single _ _).mp e ▸ hz)
    · rcases h.join_mem.mp e with ex|ex
      · exact .inr ((h.power _ _).mp (sub _ ex) _ hz)
      · exact .inr (h.omegaTrans _ ex _ hz)
  let P := fun x => ∀ s, M.isTrans s → M.mem a s → M.mem x s
  have dp : D1 M P := by
    intro C x hx
    unfold P Sets.isTrans Sets.sub
    apply Ctx.all
    refine Ctx.imp ?_ (Ctx.imp (Ctx.mem (Ctx.const _ _) C.head) (Ctx.mem (Ctx.lift hx) C.head))
    apply Ctx.all
    refine Ctx.imp (Ctx.mem C.next.head (Ctx.lift C.head)) ?_
    apply Ctx.all
    exact Ctx.imp (Ctx.mem C.next.next.head (Ctx.lift C.next.head))
      (Ctx.mem C.next.next.head (Ctx.lift (Ctx.lift C.head)))
  obtain ⟨t,ht⟩ := h.sep Y dp
  have sm : M.sub t Y := fun _ hx => ((ht _).mp hx).1
  refine ⟨t,⟨?_,(ht _).mpr ⟨h.join_mem.mpr (.inl ((h.single _ _).mpr rfl)),fun _ _ e => e⟩,
    fun _ b e _ hx => ((ht _).mp hx).2 _ b e⟩,h.countableSub sm bound⟩
  intro x hx z hz
  exact (ht z).mpr ⟨tr _ (sm _ hx) _ hz,fun s ts e => ts _ (((ht _).mp hx).2 s ts e) _ hz⟩

end IU621
