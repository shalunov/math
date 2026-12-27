import QOTags
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open IU16410 IU621
namespace IU622Bind
universe u

variable {M : Sets.{u}} {mode : IU622.Mode} {L : IU622.Data M mode}
  {i x y a b E : M.obj}

/-- Pullback restricted to the actual square. The weaker edge equivalence
of pullSequence alone would not rule out unrelated elements of a row. -/
theorem square_rows [IU611.ZF M] (L : IU622.Data M mode)
    (e : Iso M (Cantor M) L.C) :
    ∃ E, M.Map E L.κ (M.power (box M (Cantor M) (Cantor M))) ∧
      (∀ i, M.mem i L.κ → ∀ t, M.mem t (M.app E i) →
        ∃ x y, M.mem x (Cantor M) ∧ M.mem y (Cantor M) ∧ t = M.ordered x y) ∧
      ∀ i, M.mem i L.κ → ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
        (M.atPair (M.app E i) x y ↔ M.atPair (M.app L.E i) (M.app e.f x) (M.app e.f y)) := by
  have h := from611 M
  obtain ⟨R,mr,v⟩ := Recipient.pullSequence L e.map
  obtain ⟨J,sq⟩ := h.product (Cantor M) (Cantor M)
  let cut := fun i r => ∀ t, M.mem t r ↔ M.mem t J ∧ M.mem t (IU611.get M R i)
  have d : D2 M cut := by
    intro X _ _ u w
    unfold cut
    apply Ctx.all
    exact Ctx.iff (Ctx.mem X.head (Ctx.lift w)) (Ctx.conj (Ctx.mem X.head (Ctx.const _ _))
      (X.hd.memV ((X.next.cn R).get (Ctx.val u).up)))
  obtain ⟨T,mt,w⟩ := h.graph L.κ (M.power (box M (Cantor M) (Cantor M))) d (by
    intro j _
    obtain ⟨r,q⟩ := h.sep J (P := fun t => M.mem t (IU611.get M R j))
      (fun X _ p => Ctx.mem p (X.const _))
    refine ⟨r,(h.power _ _).mpr ?_,q,fun _ _ c => h.ext _ _ (fun t => (c t).trans (q t).symm)⟩
    intro t ht
    obtain ⟨_,_,u,k,rfl⟩ := (sq _).mp ((q _).mp ht).1
    exact h.in_box u k)
  refine ⟨T,mt,fun j hj _ t => (sq _).mp ((w j hj _).mp t).1,?_⟩
  intro j hj x y hx hy
  rw [← v _ hj _ _ hx hy]
  unfold Sets.atPair
  rw [w _ hj _,IU611.getMap mr hj]
  exact and_iff_right ((sq.pair h).mpr ⟨hx,hy⟩)

structure Conj (L : IU622.Data M mode) where
  e : Iso M (Cantor M) L.C
  w : Iso M (M.power (Cantor M)) (M.power L.C)
  E : M.obj
  support : ∀ x, M.mem x (Cantor M) → Support M (M.app e.f x) x
  orbit : ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
    (EZero M x y ↔ IU611.E0 M (M.app e.f x) (M.app e.f y))
  image : ∀ a, M.sub a (Cantor M) → e.Image a (M.app w.f a)
  seq : M.Map E L.κ (M.power (box M (Cantor M) (Cantor M)))
  pairs : ∀ i, M.mem i L.κ → ∀ t, M.mem t (M.app E i) →
    ∃ x y, M.mem x (Cantor M) ∧ M.mem y (Cantor M) ∧ t = M.ordered x y
  edge : ∀ i, M.mem i L.κ → ∀ x y, M.mem x (Cantor M) → M.mem y (Cantor M) →
    (M.atPair (M.app E i) x y ↔ M.atPair (M.app L.E i) (M.app e.f x) (M.app e.f y))

theorem conjugacy [IU611.ZF M] (L : IU622.Data M mode) : Nonempty (Conj L) := by
  have h := from611 M
  obtain ⟨g,mg,gi,go,sg,ker⟩ := h.binaryBridge L.cantor
  obtain ⟨v,rfl⟩ := Iso.of_bij h mg gi go
  obtain ⟨w,im⟩ := v.inv.powers h
  obtain ⟨T,mt,q,r⟩ := square_rows L v.inv
  refine ⟨v.inv,w,T,?_,?_,im,mt,q,r⟩
  · intro x hx
    have u := sg _ (v.back.2 _ hx).1
    rw [v.right _ hx] at u
    exact u
  · intro x y hx hy
    have u := ker _ _ (v.back.2 _ hx).1 (v.back.2 _ hy).1
    rw [v.right _ hx,v.right _ hy] at u
    exact u.symm

def GraphClass (L : IU622.Data M mode) (i b : M.obj) :=
  ∃ y, M.mem y L.C ∧ IU622.ClassOf M L.E L.C i y b

theorem graph_sub (v : GraphClass L i b) : M.sub b L.C := by
  obtain ⟨_,_,_,_,u⟩ := v
  exact fun _ r => ((u _).mp r).1

namespace Conj
variable (c : Conj L)

theorem point (hi : M.mem i L.κ) (hx : M.mem x (Cantor M))
    (sa : M.sub a (Cantor M)) (h : ZF M) :
    ClassOf M (M.app c.E i) x a ↔
      IU622.ClassOf M L.E L.C i (M.app c.e.f x) (M.app c.w.f a) := by
  have v := c.image a sa
  constructor
  · intro cl
    refine ⟨_,(L.relations.2 _ hi).2,fun y => ?_⟩
    by_cases hy : M.mem y L.C
    · obtain ⟨z,hz,rfl⟩ := c.e.onto _ hy
      rw [c.e.image_mem v sa hz,cl,and_iff_right hz,and_iff_right hy,c.edge _ hi _ _ hx hz]
    exact iff_of_false (fun u => hy (c.e.image_sub v sa _ u)) (fun u => hy u.1)
  · intro cl z
    by_cases hz : M.mem z (Cantor M)
    · rw [← c.e.image_mem v sa hz,Recipient.rowRead L h hi cl,
        and_iff_right (c.e.map.2 _ hz).1,and_iff_right hz,c.edge _ hi _ _ hx hz]
    exact iff_of_false (fun u => hz (sa _ u)) (fun u => hz u.1)

theorem row_class (h : ZF M) (hi : M.mem i L.κ) (sa : M.sub a (Cantor M)) :
    RowClass M c.E i a ↔ GraphClass L i (M.app c.w.f a) := by
  constructor
  · rintro ⟨r,t,x,hx,u⟩
    rw [← (h.map_eval c.seq t).2] at u
    exact ⟨_,(c.e.map.2 _ hx).1,(c.point hi hx sa h).mp u⟩
  · rintro ⟨y,hy,v⟩
    obtain ⟨x,hx,rfl⟩ := c.e.onto _ hy
    exact ⟨_,(c.seq.2 _ hi).2,x,hx,(c.point hi hx sa h).mpr v⟩

theorem rows (h : ZF M) : Rows M L.κ c.E := by
  refine ⟨L.rows,c.seq,?_⟩
  intro i hi
  obtain ⟨refl,sym,tr⟩ := L.equivalences _ hi
  have pw {x y} (t : M.atPair (M.app c.E i) x y) :
      M.mem x (Cantor M) ∧ M.mem y (Cantor M) := by
    obtain ⟨_,_,u,v,e⟩ := c.pairs _ hi _ t
    obtain ⟨rfl,rfl⟩ := h.ordered_inj e
    exact ⟨u,v⟩
  refine ⟨c.pairs i hi,fun _ hx => (c.edge _ hi _ _ hx hx).mpr (refl _ (c.e.map.2 _ hx).1),
    ?_,?_,?_⟩
  · intro x y t
    obtain ⟨u,v⟩ := pw t
    exact (c.edge _ hi _ _ v u).mpr (sym _ _ (c.e.map.2 _ u).1 (c.e.map.2 _ v).1
      ((c.edge _ hi _ _ u v).mp t))
  · intro x y z t r
    obtain ⟨u,v⟩ := pw t
    have w := (pw r).2
    exact (c.edge _ hi _ _ u w).mpr (tr _ _ _ (c.e.map.2 _ u).1 (c.e.map.2 _ v).1
      (c.e.map.2 _ w).1 ((c.edge _ hi _ _ u v).mp t) ((c.edge _ hi _ _ v w).mp r))
  · intro x a hx cl
    have sa : M.sub a (Cantor M) := fun _ v => ((cl _).mp v).1
    have small := L.small _ _ _ hi (c.e.map.2 _ hx).1 ((c.point hi hx sa h).mp cl)
    obtain ⟨v,_⟩ := c.e.cut h sa (c.image a sa)
    exact h.trans v.le small
end Conj
end IU622Bind
