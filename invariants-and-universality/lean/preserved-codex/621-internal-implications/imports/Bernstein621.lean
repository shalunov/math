import Graph621

open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {a b f g : M.obj}

/-- The graph has no noncanonical edges. -/
theorem ZF.edge_iff (h : ZF M) (hf : M.Map f a b) (x y : M.obj) :
    M.atPair f x y ↔ M.mem x a ∧ M.app f x = y := by
  refine ⟨h.map_eval hf,?_⟩
  rintro ⟨hx,rfl⟩
  exact (hf.2 _ hx).2

/-- Closed sets contain every left vertex whose inverse right vertices
are all hit by the given set. Intersect inside the model. -/
def ClosedStep (M : Sets.{u}) (a b f g s : M.obj) : Prop :=
  ∀ x, M.mem x a →
    (∀ y, M.mem y b → M.atPair g y x → ∃ z, M.mem z s ∧ M.atPair f z y) → M.mem x s

theorem ZF.stepDef (h : ZF M) (a b f g : M.obj) : D1 M (ClosedStep M a b f g) := by
  intro C s hs
  unfold ClosedStep
  apply Ctx.all
  refine Ctx.imp (Ctx.mem C.head (Ctx.const _ a)) (Ctx.imp ?_
    (Ctx.mem C.head (Ctx.lift hs)))
  apply Ctx.all
  refine Ctx.imp (Ctx.mem C.next.head (Ctx.const _ b))
    (Ctx.imp (Ctx.edge h (Ctx.const _ g) C.next.head (Ctx.lift C.head)) ?_)
  apply Ctx.ex
  exact Ctx.conj (Ctx.mem C.next.next.head (Ctx.lift (Ctx.lift (Ctx.lift hs))))
    (Ctx.edge h (Ctx.const _ f) C.next.next.head (Ctx.lift C.next.head))

theorem ZF.bernstein (h : ZF M) (hf : M.Map f a b) (fi : M.InjOn f a)
    (hg : M.Map g b a) (gi : M.InjOn g b) :
    ∃ k, M.Map k a b ∧ M.InjOn k a ∧ M.Onto k a b ∧
      ∀ x, M.mem x a → M.app f x = M.app k x ∨ M.app g (M.app k x) = x := by
  let P := fun x => ∀ s, ClosedStep M a b f g s → M.mem x s
  have dp : D1 M P := by
    intro C x hx
    unfold P
    apply Ctx.all
    exact Ctx.imp (h.stepDef a b f g _ _ C.head) (Ctx.mem (Ctx.lift hx) C.head)
  obtain ⟨L,hl⟩ := h.sep a dp
  have sub {x} (hx : M.mem x L) := ((hl x).mp hx).1
  have closed : ClosedStep M a b f g L := by
    intro x hx hp
    refine (hl x).mpr ⟨hx,fun s hs => hs x hx ?_⟩
    intro y hy he
    obtain ⟨z,hz,ez⟩ := hp y hy he
    exact ⟨z,((hl z).mp hz).2 s hs,ez⟩
  have crossed (y) (hy : M.mem y b) :
      M.mem (M.app g y) L ↔ ∃ x, M.mem x L ∧ M.app f x = y := by
    constructor
    · intro hyL
      apply Classical.byContradiction; intro hnone
      have dt : D1 M (fun x => ¬ x = M.app g y) :=
        fun _ _ hx => Ctx.neg (Ctx.eq hx (Ctx.const _ _))
      obtain ⟨T,ht⟩ := h.sep L dt
      have step : ClosedStep M a b f g T := by
        intro x hx u
        have v : ∀ r, M.mem r b → M.atPair g r x → ∃ z, M.mem z L ∧ M.atPair f z r := by
          intro r hr he
          obtain ⟨z,hz,ee⟩ := u r hr he
          exact ⟨z,((ht _).mp hz).1,ee⟩
        refine (ht x).mpr ⟨closed x hx v,?_⟩
        rintro rfl
        obtain ⟨z,hz,ez⟩ := v y hy (hg.2 y hy).2
        exact hnone ⟨z,hz,(h.map_eval hf ez).2⟩
      have t := ((hl _).mp hyL).2 T step
      exact (((ht _).mp t).2 rfl).elim
    · rintro ⟨x,hx,ex⟩
      refine closed _ (hg.2 _ hy).1 ?_
      intro r hr er
      have e := gi r y hr hy (h.map_eval hg er).2
      exact ⟨x,hx,(h.edge_iff hf _ _).mpr ⟨sub hx,ex.trans e.symm⟩⟩
  let R := fun x y => (M.mem x L ∧ M.atPair f x y) ∨ (¬M.mem x L ∧ M.atPair g y x)
  have dr : D2 M R := by
    intro C x y hx hy
    have l := Ctx.mem hx (C.const L)
    exact Ctx.disj (Ctx.conj l (Ctx.edge h (C.const f) hx hy))
      (Ctx.conj (Ctx.neg l) (Ctx.edge h (C.const g) hy hx))
  have unique (x) (hx : M.mem x a) :
      ∃ y, M.mem y b ∧ R x y ∧ ∀ z, M.mem z b → R x z → z = y := by
    by_cases e : M.mem x L
    · refine ⟨_,(hf.2 _ hx).1,.inl ⟨e,(hf.2 _ hx).2⟩,?_⟩
      rintro z _ (⟨_,p⟩|⟨ne,_⟩)
      · exact (h.map_eval hf p).2.symm
      · exact (ne e).elim
    · have ex : ∃ y, M.mem y b ∧ M.atPair g y x := by
        apply Classical.byContradiction; intro hn
        exact e (closed x hx (fun y hy p => (hn ⟨y,hy,p⟩).elim))
      obtain ⟨y,hy,p⟩ := ex
      refine ⟨y,hy,.inr ⟨e,p⟩,?_⟩
      rintro z hz (⟨l,_⟩|⟨_,q⟩)
      · exact (e l).elim
      · exact gi z y hz hy ((h.map_eval hg q).2.trans (h.map_eval hg p).2.symm)
  obtain ⟨k,hk,rule⟩ := h.graph a b dr unique
  have inj (x z y) (hx : M.mem x a) (hz : M.mem z a) (p : R x y) (q : R z y) : x = z := by
    rcases p with ⟨lx,p⟩|⟨nx,p⟩ <;> rcases q with ⟨lz,q⟩|⟨nz,q⟩
    · exact fi x z hx hz ((h.map_eval hf p).2.trans (h.map_eval hf q).2.symm)
    · obtain ⟨hy,ey⟩ := h.map_eval hg q
      exact (nz (ey ▸ (crossed y hy).mpr ⟨x,lx,(h.map_eval hf p).2⟩)).elim
    · obtain ⟨hy,ey⟩ := h.map_eval hg p
      exact (nx (ey ▸ (crossed y hy).mpr ⟨z,lz,(h.map_eval hf q).2⟩)).elim
    · exact (h.map_eval hg p).2.symm.trans (h.map_eval hg q).2
  refine ⟨k,hk,fun x z hx hz e => inj _ _ _ hx hz (rule x hx) (e.symm ▸ rule z hz),?_,?_⟩
  · intro y hy
    have ex : ∃ x, M.mem x a ∧ R x y := by
      by_cases l : M.mem (M.app g y) L
      · obtain ⟨x,hx,ex⟩ := (crossed y hy).mp l
        exact ⟨x,sub hx,.inl ⟨hx,(h.edge_iff hf _ _).mpr ⟨sub hx,ex⟩⟩⟩
      · exact ⟨_,(hg.2 _ hy).1,.inr ⟨l,(hg.2 _ hy).2⟩⟩
    obtain ⟨x,hx,p⟩ := ex
    obtain ⟨w,_,_,u⟩ := unique x hx
    exact ⟨x,hx,(u _ (hk.2 x hx).1 (rule x hx)).trans (u y hy p).symm⟩
  · intro x hx
    rcases rule x hx with ⟨_,p⟩|⟨_,p⟩
    · exact .inl (h.map_eval hf p).2
    · exact .inr (h.map_eval hg p).2

end IU621
