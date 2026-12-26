import Tag621

open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {k E i j a b c f g x y S q d p r : M.obj}

theorem ZF.irrefl (h : ZF M) (x : M.obj) : ¬ M.mem x x := by
  have hx := (h.single x x).mpr rfl
  obtain ⟨y,hy,ny⟩ := h.foundation _ (fun e => h.empty x (e ▸ hx))
  have e := (h.single _ _).mp hy
  subst y
  exact fun hxx => ny x hxx hx

theorem ZF.asym (h : ZF M) (xy : M.mem x y) : ¬ M.mem y x := by
  have hx := (h.pair x y x).mpr (Or.inl rfl)
  have hy := (h.pair x y y).mpr (Or.inr rfl)
  obtain ⟨z,hz,nz⟩ := h.foundation _ (fun e => h.empty x (e ▸ hx))
  rcases (h.pair _ _ _).mp hz with rfl|rfl
  · exact fun yx => nz _ yx hy
  · exact (nz _ xy hx).elim

theorem ZF.comp (h : ZF M) (hf : M.Map f a b) (hg : M.Map g b c) :
    ∃ u, M.Map u a c ∧ ∀ x, M.mem x a → M.app u x = M.app g (M.app f x) := by
  let R := fun x z => ∃ y, M.atPair f x y ∧ M.atPair g y z
  have dr : D2 M R := by
    intro C x z hx hz
    unfold R
    apply Ctx.ex
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift hx) C.head)
      (Ctx.edge h (Ctx.const _ _) C.head (Ctx.lift hz))
  have ev {x z} (e : R x z) : M.app g (M.app f x) = z := by
    obtain ⟨y,p,t⟩ := e
    rw [(h.map_eval hf p).2]
    exact (h.map_eval hg t).2
  obtain ⟨u,hu,e⟩ := h.graph a c dr (by
    intro x hx
    obtain ⟨hy,p⟩ := hf.2 _ hx
    obtain ⟨hz,t⟩ := hg.2 _ hy
    exact ⟨_,hz,⟨_,p,t⟩,fun _ _ z => (ev z).symm⟩)
  exact ⟨u,hu,fun x hx => (ev (e x hx)).symm⟩

theorem ZF.trans (h : ZF M) (hab : M.AtMost a b) (hbc : M.AtMost b c) : M.AtMost a c := by
  obtain ⟨f,hf,fi⟩ := hab
  obtain ⟨g,hg,gi⟩ := hbc
  obtain ⟨u,hu,e⟩ := h.comp hf hg
  refine ⟨u,hu,?_⟩
  intro x y hx hy he
  rw [e x hx,e y hy] at he
  exact fi _ _ hx hy (gi _ _ (hf.2 _ hx).1 (hf.2 _ hy).1 he)

def FirstRow (M : Sets.{u}) (k E a i : M.obj) : Prop :=
  RowClass M E i a ∧ ∀ j, M.mem j k → RowClass M E j a → i = j ∨ M.mem i j

/-- A single graph chooses the least tag of each untagged class. -/
theorem Rows.first (hr : Rows M k E) (h : ZF M) (hs : Family M k E S) :
    ∃ l, M.Map l S k ∧ ∀ a, M.mem a S → FirstRow M k E a (M.app l a) := by
  have dr : D2 M (FirstRow M k E) := by
    intro C a i ha hi
    unfold FirstRow
    refine Ctx.conj (h.rowDef E _ _ _ hi ha) ?_
    apply Ctx.all
    exact Ctx.imp (Ctx.mem C.head (Ctx.const _ _))
      (Ctx.imp (h.rowDef E _ _ _ C.head (Ctx.lift ha))
        (Ctx.disj (Ctx.eq (Ctx.lift hi) C.head) (Ctx.mem (Ctx.lift hi) C.head)))
  apply h.graph S k dr
  intro a ha
  obtain ⟨i,hi,ei⟩ := (hs _).mp ha
  obtain ⟨T,ht⟩ := h.sep k (P := fun j => RowClass M E j a)
    (fun C _ hj => h.rowDef E _ _ _ hj (C.const _))
  obtain ⟨l,hl,least⟩ := h.minOrd hr.ordinal (fun _ hj => ((ht _).mp hj).1)
    ⟨i,(ht _).mpr ⟨hi,ei⟩⟩
  obtain ⟨hlk,el⟩ := (ht _).mp hl
  refine ⟨l,hlk,⟨el,fun j hj ej => least j ((ht _).mpr ⟨hj,ej⟩)⟩,?_⟩
  intro j hj ej
  rcases ej.2 l hlk el with e|e
  · exact e
  · exact (least j ((ht _).mpr ⟨hj,ej.1⟩)).elim Eq.symm (fun t => (h.asym e t).elim)

/-- The global forgetting map and its right inverse both belong to M. -/
theorem Rows.split (hr : Rows M k E) (h : ZF M) (hs : Family M k E S)
    (hd : Tagged M k E (Cantor M) d) :
    ∃ forget tag, M.Map forget d S ∧ M.Map tag S d ∧ M.InjOn tag S ∧
      (∀ i a, M.atPair d i a → M.app forget (M.ordered i a) = a) ∧
      ∀ a, M.mem a S → M.app forget (M.app tag a) = a := by
  obtain ⟨l,ml,least⟩ := hr.first h hs
  let F := fun t a => ∃ i, t = M.ordered i a
  have df : D2 M F := by
    intro C t a ht ha
    unfold F
    apply Ctx.ex
    exact Ctx.orderedEq h (Ctx.lift ht) C.head (Ctx.lift ha)
  obtain ⟨v,mv,e⟩ := h.graph d S df (by
    intro t ht
    obtain ⟨i,a,hi,ra,_,rfl⟩ := (hd _).mp ht
    refine ⟨a,(hs _).mpr ⟨i,hi,ra⟩,⟨i,rfl⟩,?_⟩
    rintro b _ ⟨_,eb⟩
    exact (h.ordered_inj eb).2.symm)
  have forget (i a) (ha : M.atPair d i a) : M.app v (M.ordered i a) = a := by
    obtain ⟨_,et⟩ := e _ ha
    exact (h.ordered_inj et).2.symm
  let T := fun a t => ∃ i, M.atPair l a i ∧ t = M.ordered i a
  have dt : D2 M T := by
    intro C a t ha ht
    unfold T
    apply Ctx.ex
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift ha) C.head)
      (Ctx.orderedEq h (Ctx.lift ht) C.head (Ctx.lift ha))
  obtain ⟨u,mu,ev⟩ := h.graph S d dt (by
    intro a ha
    obtain ⟨hi,ei⟩ := ml.2 _ ha
    have ra := (least a ha).1
    refine ⟨_,(hd.pair h).mpr ⟨hi,ra,hr.inhabited h hi ra⟩,⟨_,ei,rfl⟩,?_⟩
    rintro _ _ ⟨i,e',rfl⟩
    rw [(h.map_eval ml e').2])
  have left (a) (ha : M.mem a S) : M.app v (M.app u a) = a := by
    obtain ⟨i,_,ei⟩ := ev _ ha
    have hm := (mu.2 _ ha).1
    rw [ei] at hm ⊢
    exact forget _ _ hm
  refine ⟨v,u,mv,mu,?_,forget,left⟩
  intro a b ha hb eq
  exact (left _ ha).symm.trans ((congrArg (M.app v) eq).trans (left _ hb))

/-- Totalize a partial classifier only on inputs not belonging to its row. -/
theorem ZF.extend (h : ZF M) (hf : M.Map f a b) (c : M.obj) (hb : M.mem y b) :
    ∃ g, M.Map g c b ∧ ∀ x, M.mem x c → M.mem x a → M.app g x = M.app f x := by
  let R := fun x z => M.atPair f x z ∨ (¬M.mem x a ∧ z = y)
  have dr : D2 M R := fun C _ _ hx hz => Ctx.disj (Ctx.edge h (C.const _) hx hz)
    (Ctx.conj (Ctx.neg (Ctx.mem hx (C.const _))) (Ctx.eq hz (C.const _)))
  obtain ⟨g,hg,ev⟩ := h.graph c b dr (by
    intro x _
    by_cases e : M.mem x a
    · refine ⟨_,(hf.2 x e).1,.inl (hf.2 x e).2,?_⟩
      rintro z _ (hz|⟨n,_⟩)
      · exact (h.map_eval hf hz).2.symm
      · exact (n e).elim
    · refine ⟨y,hb,.inr ⟨e,rfl⟩,?_⟩
      rintro z _ (hz|⟨_,ey⟩)
      · exact (e (h.map_eval hf hz).1).elim
      · exact ey)
  refine ⟨g,hg,?_⟩
  intro x hx ha
  exact (h.map_eval hf ((ev _ hx).resolve_right (fun e => e.1 ha))).2.symm

theorem ZF.projections (h : ZF M) (hp : Product M a b p) :
    ∃ l r, M.Map l p a ∧ M.Map r p b ∧
      ∀ t, M.mem t p → t = M.ordered (M.app l t) (M.app r t) := by
  let L := fun t x => ∃ y, t = M.ordered x y
  let R := fun t y => ∃ x, t = M.ordered x y
  have dl : D2 M L := by
    intro C t x ht hx
    unfold L
    apply Ctx.ex
    exact Ctx.orderedEq h (Ctx.lift ht) (Ctx.lift hx) C.head
  have dr : D2 M R := by
    intro C t y ht hy
    unfold R
    apply Ctx.ex
    exact Ctx.orderedEq h (Ctx.lift ht) C.head (Ctx.lift hy)
  obtain ⟨l,ml,el⟩ := h.graph p a dl (by
    intro t ht
    obtain ⟨x,y,hx,_,rfl⟩ := (hp _).mp ht
    exact ⟨x,hx,⟨y,rfl⟩,fun _ _ ⟨_,e⟩ => (h.ordered_inj e).1.symm⟩)
  obtain ⟨r,mr,er⟩ := h.graph p b dr (by
    intro t ht
    obtain ⟨x,y,_,hy,rfl⟩ := (hp _).mp ht
    exact ⟨y,hy,⟨x,rfl⟩,fun _ _ ⟨_,e⟩ => (h.ordered_inj e).2.symm⟩)
  refine ⟨l,r,ml,mr,?_⟩
  intro t ht
  obtain ⟨_,e⟩ := el t ht
  obtain ⟨_,e'⟩ := er t ht
  exact e.trans (congrArg (M.ordered _) (h.ordered_inj (e.symm.trans e')).2)

end IU621
