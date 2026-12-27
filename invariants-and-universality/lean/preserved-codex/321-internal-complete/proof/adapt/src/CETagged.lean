import CEPreimage
import CEConcat
open IU16410 IU823FO Classical
noncomputable section
namespace CE321.Bridge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {w v w' v' e lft D : M.obj} {n m i j : N M}
def marked (k : N M) (d w : M.obj) := graph M d fun a => attach k (read M w a)
theorem vmarked {n : Γ → N M} (u : Num A n) (a : V A f) (b : V A g) :
    V A (fun t => marked (n t) (f t) (g t)) := by
  unfold marked; apply dgraph a; apply vattach <;> pf
theorem read_mark (k : N M) (w : M.obj) (h : M.mem x D) :
    read M (marked k D w) x = attach k (read M w x) :=
  read_graph (by apply vattach <;> pf) h
theorem mark_tuple (k : N M) (p : Tuple M D w) : Tuple M D (marked k D w) := by
  refine ⟨graph_canon _ (by apply vattach <;> pf),?_⟩
  intro a ha; rw [read_mark _ _ ha]; exact write_listed _ (p.2 _ ha)
theorem mark_distinct (k : N M) (p : Tuple M D w) (d : Distinct M D w) :
    Distinct M D (marked k D w) := by
  intro a b ha hb h
  rw [read_mark _ _ ha,read_mark _ _ hb] at h
  exact d _ _ ha hb (attach_inj _ (p.2 _ ha) (p.2 _ hb) h)
theorem mark_cross (t : i ≠ j) (p : Tuple M D w) (q : Tuple M D v) :
    ∀ a b, M.mem a D → M.mem b D → read M (marked i D w) a ≠ read M (marked j D v) b := by
  intro a b ha hb h
  rw [read_mark _ _ ha,read_mark _ _ hb] at h
  have u : M.mem (stamp i (blank M)) (attach i (read M w a)) :=
    (mem_attach _ _ _).mpr ⟨_,.inr rfl,rfl⟩
  exact t (disjoint_tags (p.2 _ ha) (q.2 _ hb) u (h ▸ u))
theorem marked_col (k : N M) (p : Tuple M D w) (r : M.sub x M.omega) :
    col M D (marked k D w) (stamp k x) = col M D w x := by
  apply M.ext; intro a; rw [mem_col,mem_col]; apply and_congr_right; intro h
  rw [read_mark _ _ h,attached (p.2 _ h) k r]
theorem marked_top (k : N M) (D w : M.obj) :
    col M D (marked k D w) (stamp k (blank M)) = D := by
  apply M.ext; intro a; rw [mem_col]
  refine ⟨And.left, fun h => ⟨h,?_⟩⟩
  rw [read_mark _ _ h]; exact (mem_attach _ _ _).mpr ⟨_,.inr rfl,rfl⟩
theorem mark_off (k : N M) (p : Tuple M D w)
    (h : ∀ z, M.sub z M.omega ∨ z = blank M → x ≠ stamp k z) :
    col M D (marked k D w) x = M.empty := by
  apply subeq _ (emsub _)
  intro a ha
  obtain ⟨b,q⟩ := (mem_col _ _ _ _).mp ha; rw [read_mark _ _ b] at q
  obtain ⟨z,s,t⟩ := (mem_attach _ _ _).mp q
  exact (h z (letter (p.2 _ b) s) t).elim

theorem mark_axis (t : i ≠ j) (p : Tuple M D w) (z : M.sub x M.omega ∨ x = blank M) :
    col M D (marked i D w) (stamp j x) = M.empty :=
  mark_off i p fun _ h e => t (stamp_inj h z e.symm).1

theorem mark_joint (k : N M) (p : Tuple M a w) (q : Tuple M b v) :
    joint M a b (marked k a w) (marked k b v) = joint M a b w v := by
  have H := in_joint (M:=M) a b w v
  have K := in_joint (M:=M) a b (marked k a w) (marked k b v)
  apply subeq
  · intro z hz
    apply ((mem_joint _ _ _ _ _).mp hz).2 _ (show Meets M a b (marked k a w) (marked k b v)
      (joint M a b w v) from ⟨H.1,H.2.1,H.2.2.1,?_⟩)
    intro x _
    by_cases e : ∃ y, (M.sub y M.omega ∨ y = blank M) ∧ x = stamp k y
    · rcases e with ⟨y,r|rfl,rfl⟩
      · rw [marked_col k p r,marked_col k q r]; exact H.2.2.2 _ r
      rw [marked_top,marked_top]; exact H.2.1
    have u := fun z h g => e ⟨z,h,g⟩
    rw [mark_off k p u,mark_off k q u]; exact H.1
  intro z hz
  apply ((mem_joint _ _ _ _ _).mp hz).2 _ (show Meets M a b w v
    (joint M a b (marked k a w) (marked k b v)) from ⟨K.1,K.2.1,K.2.2.1,?_⟩)
  intro x r; rw [← marked_col k p r,← marked_col k q r]
  exact K.2.2.2 _ (stamp_real _ _)

theorem mark_shape (k : N M) (p : Tuple M a w) : shape M a (marked k a w) = shape M a w := by
  have e := mark_joint k p p
  apply M.ext; intro x
  constructor
  · intro h; obtain ⟨y,t⟩ := (projects (in_joint a a (marked k a w) (marked k a w))).1 x h
    rw [e] at t; exact ((at_joint _ _ _ _ _ _).mp t).1
  intro h; obtain ⟨y,t⟩ := (projects (in_joint a a w w)).1 x h
  rw [← e] at t; exact ((at_joint _ _ _ _ _ _).mp t).1

theorem pre_lift (e : M.obj) (k : N M) (p : Tuple M a w) :
    liftTuple M (pre e k) a w = liftTuple M e a (marked k a w) := by
  apply graph_congr _ (by pf) (by pf)
  intro x hx; rw [read_pre _ _ (p.2 _ hx),read_mark _ _ hx]

theorem maps_in (h : IU311Internal.Copy M e lft) (a) (p : Listed M a) :
    Listed M (read M e a) ∧ Endless M (read M e a) := output (h.2.2.1 _ ((listed _).mpr p))

theorem copy (h : IU311Internal.Copy M e lft) : Copy M e := by
  refine ⟨maps_in h,fun x y p q => h.2.1 x y ((IU311Internal.mem_setsH _ _).mpr ((listed _).mpr p))
    ((IU311Internal.mem_setsH _ _).mpr ((listed _).mpr q)),⟨_,borel h.2.2.2.1⟩,?_⟩
  intro n m w v p q
  have g := h.2.2.2.2 _ _ (plus n m).ok ((vector _ _).mpr (cat_tuple p q))
  rw [act_eq,cat_lift,cat_equal] at g; exact g.symm

theorem pre_copy (h : Copy M e) (k : N M) : Copy M (pre e k) := by
  obtain ⟨f,H⟩ := h.borel
  refine ⟨?_,?_,preBorel H k,?_⟩
  · intro a p; rw [read_pre _ _ p]; exact h.maps _ (write_listed k p)
  · intro a b p q t; rw [read_pre _ _ p,read_pre _ _ q] at t
    exact attach_inj k p q (h.injective _ _ (write_listed k p) (write_listed k q) t)
  intro n m w v p q
  rw [pre_lift _ _ p,pre_lift _ _ q,h.preserves n m _ _ (mark_tuple k p) (mark_tuple k q),
    mark_joint _ p q]

end CE321.Bridge
