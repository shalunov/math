import ReadSketch

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {R W X : V}

def Dead (X W P j x : V) := M.App W j x ∧ ¬ M.E x P ∧
  ∀ c, M.App X j c → ¬ M.App W c x

theorem dead_closed (tree : h.Tree X) (win : h.Windows W) (opn : h.CapOpen P)
    (hj : M.E j M.N) (e : ∀ t, M.E t C ↔ M.E t h.tape ∧ Dead (M:=M) X W P j t) :
    h.ClosedIn C := by
  refine ⟨fun _ v => ((e _).mp v).1,?_⟩
  intro t ht no
  by_cases b : M.App W j t
  · by_cases tp : M.E t P
    · obtain ⟨n,hn,wn⟩ := h.whole_eventual opn tp
      exact ⟨n,hn,fun _ hy s v => ((e _).mp v).2.2.1 (wn _ (fun _ f => f) _ hy s)⟩
    have ex : ∃ c, M.App X j c ∧ M.App W c t := by
      apply Classical.byContradiction
      exact fun ne => no ((e _).mpr ⟨ht,b,tp,fun _ a d => ne ⟨_,a,d⟩⟩)
    obtain ⟨c,jc,wc⟩ := ex
    obtain ⟨_,_,_,dc⟩ := (tree _ _).mp jc
    obtain ⟨n,hn,wn⟩ := win c (h.node_nat dc)
    exact ⟨n,hn,fun _ hy s v => ((e _).mp v).2.2.2 c jc (wn _ _ ht hy s wc)⟩
  obtain ⟨n,hn,wn⟩ := win j hj
  exact ⟨n,hn,fun _ hy s v => b (wn _ _ hy ht (same_flip s) ((e _).mp v).2.1)⟩

structure Pruned (R X W j O : V) : Prop where
  tree : h.Tree X
  windows : h.Windows W
  close : ∀ j x, M.App W j x → h.CloseNode R j x
  positive : h.CoinPositive O
  root : ∀ y, M.E y h.reals → h.Node j M.zero y
  start : ∀ x, M.E x h.tape → ¬ M.E x O → M.App W j x
  step : ∀ x, M.E x h.tape → ¬ M.E x O → ∀ i, M.E i M.N → M.App W i x →
    ∃ c, M.App X i c ∧ M.App W c x

theorem sketch_prune (rd : h.Reading A G R) (hk : M.E k M.N)
    (big : ∀ P, h.PrefixCap k h.tape P → ∃ y r t, M.App R y (M.op r t) ∧ ¬ M.E r P)
    (tree : h.Tree X) (sk : h.Sketch R (M.succ (M.succ k)) W)
    (cp : h.PrefixCap (M.succ (M.succ k)) h.tape P)
    (miss : ∀ j x, h.Projected R j x → ¬ M.App W j x → M.E x P)
    (cq : h.PrefixCap (M.succ (M.succ k)) h.tape Q)
    (dead : ∀ j x, M.E j M.N → M.E x h.tape → Dead (M:=M) X W P j x → M.E x Q) :
    ∃ j O, h.Pruned R X W j O := by
  obtain ⟨Z,cz,pz,qz⟩ := h.cap_pair (h.ind.2 _ hk) cp cq
  obtain ⟨y,hy,_⟩ := h.const_stream h.ind.1
  obtain ⟨j,hj,d⟩ := h.node_exists h.ind.1 hy
  have root (v) (hv : M.E v h.reals) := h.node_change d hv
    (fun _ e => (h.empty e).elim)
  obtain ⟨O,eo⟩ := h.sep h.tape (fun x => M.E x Z ∨ ¬ M.App W j x) (by zf_form)
  have opn : h.CapOpen O := by
    refine h.cap_near (fun _ e => ((eo _).mp e).1) ?_
    intro x xo
    obtain ⟨hx,xz|no⟩ := (eo _).mp xo
    · obtain ⟨n,hn,wn⟩ := h.whole_eventual (h.cap_open cz) xz
      exact ⟨n,hn,fun _ hu s => (eo _).mpr ⟨hu,.inl (wn _ (fun _ e => e) _ hu s)⟩⟩
    obtain ⟨n,hn,wn⟩ := sk.windows j hj
    exact ⟨n,hn,fun _ hu s => (eo _).mpr ⟨hu,.inr
      (fun v => no (wn _ _ hu hx (same_flip s) v))⟩⟩
  refine ⟨j,O,tree,sk.windows,sk.close,⟨opn.1,opn.2,_,h.ind.2 _ hk,?_⟩,root,?_,?_⟩
  · intro U cu
    obtain ⟨V',cv,zv,uv⟩ := h.cap_pair hk cz cu
    obtain ⟨v,r,t,a,no⟩ := big _ cv
    obtain ⟨hv,hr,_⟩ := rd.typed _ _ _ a
    exact ⟨r,hr,fun e => no (zv _ (((eo _).mp e).2.elim id (fun f =>
      pz _ (miss _ _ ⟨_,v,t,root v hv,a⟩ f)))),fun e => no (uv _ e)⟩
  · intro x hx no
    exact Classical.byContradiction fun f => no ((eo _).mpr ⟨hx,.inr f⟩)
  · intro x hx no i hi e
    have nz (a : M.E x Z) := no ((eo _).mpr ⟨hx,.inl a⟩)
    apply Classical.byContradiction
    intro f
    exact nz (qz _ (dead i x hi hx ⟨e,fun a => nz (pz _ a),fun _ a b => f ⟨_,a,b⟩⟩))

end
end IU872.ZF.Ops.Model

