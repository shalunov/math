import Slices621
open IU16410
namespace IU621
universe u

/-- A single instance of the arity-two perfect-set fusion problem,
entirely on the Cantor space. No anchors or prescribed cylinders. -/
def BinaryCopy (M : Sets.{u}) : Prop :=
  ∀ F, Cover M (Cantor M) F → ∃ j, ContinuousCopy M (Cantor M) j ∧
    ∀ a b, M.mem a (Cantor M) → M.mem b (Cantor M) → a ≠ b →
      ∀ i, M.mem i M.omega → ¬ M.atPair (M.app F i) (M.app j a) (M.app j b)

variable {M : Sets.{u}} {P f g F : M.obj}

def DoubleTest (M : Sets.{u}) (f g F i x y : M.obj) : Prop :=
  ∃ a b c R, M.atPair f x a ∧ M.atPair g x b ∧ M.atPair g y c ∧ M.atPair F i R ∧
    (M.atPair R a c ∨ M.atPair R b c)

theorem ZF.doubleDef (h : ZF M) (f g F : M.obj) : D3 M (DoubleTest M f g F) := by
  intro C i x y hi hx hy
  unfold DoubleTest
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  apply Ctx.ex
  have a := Ctx.lift (Ctx.lift (Ctx.lift C.head))
  have b := Ctx.lift (Ctx.lift C.next.head)
  have c := Ctx.lift C.next.next.head
  have r := C.next.next.next.head
  have v := Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hx)))
  exact Ctx.conj (Ctx.edge h (Ctx.const _ _) v a)
    (Ctx.conj (Ctx.edge h (Ctx.const _ _) v b)
      (Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hy)))) c)
        (Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift (Ctx.lift (Ctx.lift hi)))) r)
          (Ctx.disj (Ctx.edge h r a c) (Ctx.edge h r b c)))))

theorem Window.twoTests (u : Window M P f) (v : Window M P g)
    (h : ZF M) (cf : Cover M P F) :
    ∃ G, Cover M (Cantor M) G ∧ ∀ i x y, M.mem i M.omega →
      M.mem x (Cantor M) → M.mem y (Cantor M) →
      (M.atPair (M.app G i) x y ↔ M.atPair (M.app F i) (M.app f x) (M.app g y) ∨
        M.atPair (M.app F i) (M.app g x) (M.app g y)) := by
  obtain ⟨G,mg,ev⟩ := h.relations M.omega (Cantor M) (h.doubleDef f g F)
  have e (i x y) (hi : M.mem i M.omega) (hx : M.mem x (Cantor M)) (hy : M.mem y (Cantor M)) :
      M.atPair (M.app G i) x y ↔ M.atPair (M.app F i) (M.app f x) (M.app g y) ∨
        M.atPair (M.app F i) (M.app g x) (M.app g y) := by
    refine (ev _ hi _ _ hx hy).trans ⟨?_,fun t => ⟨_,_,_,_,(u.copy.1.2 _ hx).2,
      (v.copy.1.2 _ hx).2,(v.copy.1.2 _ hy).2,(cf.1.2 _ hi).2,t⟩⟩
    rintro ⟨a,b,c,r,xa,xb,yc,ir,t⟩
    rw [(h.map_eval u.copy.1 xa).2,(h.map_eval v.copy.1 xb).2,(h.map_eval v.copy.1 yc).2,
      (h.map_eval cf.1 ir).2]
    exact t
  refine ⟨G,⟨mg,?_⟩,e⟩
  intro i hi x y n hx hy hn
  obtain ⟨a,b,l,ha,hb,hl,nl,xa,yb,no⟩ := u.pullTest v h (cf.2 _ hi) _ _ _ hx hy hn
  obtain ⟨c,d,m,hc,hd,hm,lm,ac,bd,no'⟩ := v.pullTest v h (cf.2 _ hi) _ _ _ ha hb hl
  refine ⟨c,d,m,hc,hd,hm,fun _ t => lm _ (nl _ t),
    xa.chain (ac.cut nl),yb.chain (bd.cut nl),?_⟩
  intro z w hz hw cz dw t
  exact ((e _ _ _ hi hz hw).mp t).elim
    (no _ _ hz hw (ac.chain (cz.cut lm)) (bd.chain (dw.cut lm))) (no' _ _ hz hw cz dw)

/-- Take the image of one unused branch in the first window and
the entire complementary clopen copy in the second. -/
theorem ZF.binaryToMycielski (h : ZF M) (binary : BinaryCopy M) : Mycielski M := by
  intro P F pp cf x y n hx hy hn
  obtain ⟨f,u,ax⟩ := h.window pp hx hn
  obtain ⟨g,v,by'⟩ := h.window pp hy hn
  obtain ⟨G,cg,test⟩ := u.twoTests v h cf
  obtain ⟨j,c,avoid⟩ := binary G cg
  obtain ⟨k,d,nz⟩ := h.offZero
  obtain ⟨l,cl,el⟩ := c.after h d
  obtain ⟨r,cr,er⟩ := v.copy.after h cl
  have base := (c.1.2 _ h.emptyReal).1
  refine ⟨_,r,(u.copy.1.2 _ base).1,ax _ base,cr,?_,?_⟩
  · intro z hz
    rw [er _ hz,el _ hz]
    have h' := (d.1.2 _ hz).1
    have h'' := (c.1.2 _ h').1
    exact ⟨by' _ h'',fun _ hi t => avoid _ _ h.emptyReal h' (nz _ hz) _ hi
      ((test _ _ _ hi base h'').mpr (.inl t))⟩
  · intro z w hz hw ne i hi
    rw [er _ hz,er _ hw,el _ hz,el _ hw]
    have a := (d.1.2 _ hz).1
    have b := (d.1.2 _ hw).1
    exact fun t => avoid _ _ a b (fun e => ne (d.2.1 _ _ hz hw e)) _ hi
      ((test _ _ _ hi (c.1.2 _ a).1 (c.1.2 _ b).1).mpr (.inr t))

end IU621
