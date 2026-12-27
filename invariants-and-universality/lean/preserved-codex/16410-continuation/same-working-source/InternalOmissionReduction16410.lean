import HostRelation16410
/-! Pool the internally coded small receivers, omit an incidence matrix,
and read it back through homomorphisms preserving the central element. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel
universe u
variable {M : ZFCModel.{u}} {S H : GroupCode M} {f : M.obj}

def sendPoint (h : Hom S H f) (x : Point S) : Point H :=
  ⟨M.ev f x.v, ev_mem h.1 x.mem⟩

theorem send_mul (h : Hom S H f) (x y : Point S) :
    sendPoint h (x*y) = sendPoint h x * sendPoint h y := by
  apply Point.ext
  change M.ev f (x*y).v = H.prod (M.ev f x.v) (M.ev f y.v)
  rw [ev_map h.1 (x*y).mem,ev_map h.1 x.mem,ev_map h.1 y.mem]
  exact h.2.2 _ _ x.mem y.mem

def Incidence (S : GroupCode M) (z : Point S) (D θ A : M.obj) :=
  ∃ l r, M.Map l D S.carrier ∧ M.Map r θ S.carrier ∧
    ∀ i j, M.mem i D → M.mem j θ → ∀ x y : Point S,
      x.v = M.ev l i → y.v = M.ev r j →
      (M.atPair A i j → x*y=z*(y*x)) ∧ (¬M.atPair A i j → x*y=y*x)

theorem lift_label {D g k l : M.obj} (h : Hom S H f) (w : M.Map g H.carrier k)
    (p : M.Map l D S.carrier) :
    ∃ u, M.Map u D k ∧ ∀ i, M.mem i D → M.ev u i = M.ev g (M.ev f (M.ev l i)) :=
  M.func D k _ (by ev16410) (fun _ m => ev_mem w (ev_mem h.1 (ev_mem p m)))

theorem recover_matrix {k R D θ A g : M.obj} {z : Point S}
    (p : Incidence S z D θ A) (h : Hom S H f) (v : M.app f z.v ≠ H.id)
    (w : M.Map g H.carrier k)
    (label : ∀ x y : Point H, M.atPair R (M.ev g x.v) (M.ev g y.v) ↔ x*y ≠ y*x) :
    ∃ u r, M.Map u D k ∧ M.Map r θ k ∧
      ∀ i j, M.mem i D → M.mem j θ →
        (M.atPair A i j ↔ M.atPair R (M.ev u i) (M.ev r j)) := by
  obtain ⟨l,r,a,b,e⟩ := p
  obtain ⟨u,o,s⟩ := lift_label h w a
  obtain ⟨t,c,d⟩ := lift_label h w b
  refine ⟨u,t,o,c,fun i j mi mj => ?_⟩
  let x : Point S := ⟨_,ev_mem a mi⟩
  let y : Point S := ⟨_,ev_mem b mj⟩
  have w := e i j mi mj x y rfl rfl
  rw [s i mi,d j mj]
  apply Iff.trans _ (label (sendPoint h x) (sendPoint h y)).symm
  rw [←send_mul,←send_mul]
  constructor
  · intro m q
    rw [w.1 m,send_mul h z] at q
    have ne : sendPoint h z ≠ 1 :=
      fun p => v ((ev_map h.1 z.mem).symm.trans (congrArg Point.v p))
    exact ne (mul_right_cancel (q.trans (one_mul _).symm))
  · exact fun n => Classical.byContradiction fun no => n (congrArg (sendPoint h) (w.2 no))

/-- The remaining algebraic construction has no host list, no nonembedding
premise and no omission assumption. It asks for a group coding an arbitrary
internally given bipartite incidence matrix. -/
def IncidenceGroups (M : ZFCModel.{u}) :=
  ∀ θ p D A, M.InfiniteCard θ → Prime M p → M.AtMost D θ → M.Rel D θ A (M.atPair A) →
    ∃ S : GroupCode M, S.Profile θ p ∧ ∃ z : Point S, S.central z.v ∧ z ≠ 1 ∧
      S.powerOne z.v p ∧ Incidence S z D θ A

theorem central_of_incidence (build : IncidenceGroups M) : CentralOmission M := by
  intro δ k c θ p hδ hk pow cf lt next hp A small
  obtain ⟨R,g⟩ := common_graph hk small
  obtain ⟨D,d⟩ := M.cartesian δ θ
  obtain ⟨a,u,omitted⟩ := binary_obstruction hδ hk pow cf lt next R d
  have hc := cof_inf hδ hk pow cf
  have le := next.1.1.1 _ next.2.1
  have ht : M.InfiniteCard θ := ⟨next.1,.inr (hc.2.elim
    (fun e => e ▸ next.2.1) (fun i => le _ i))⟩
  obtain ⟨Z,e⟩ := M.cartesian θ θ
  have low := ZFCModel.trans (product_bound d e
    (sub_bound (next.1.1.1 _ (le _ (konig hδ hk pow cf)))) (M.refl_bound θ)) (square ht e)
  obtain ⟨S,s,z,q,ne,w,m⟩ := build θ p D a ht hp low u
  refine ⟨S,s,z.v,q,fun p => ne (Point.ext p),w,fun i b f h => ?_⟩
  apply Classical.byContradiction
  intro v
  obtain ⟨r,t,l⟩ := g i b
  obtain ⟨x,y,k,j,o⟩ := recover_matrix m h v t l
  exact omitted _ _ k j o
end IU16410
