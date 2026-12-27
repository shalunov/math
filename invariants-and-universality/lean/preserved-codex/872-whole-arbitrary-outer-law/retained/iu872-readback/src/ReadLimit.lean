import ReadPath

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {R X W : V}

def Tracks (w y : V) := M.E y h.reals ∧ ∀ n i, M.App w n i → h.Node i n y

theorem path_limit (pr : h.Pruned R X W j O) (pw : PathIn (M:=M) X W j x w) :
    ∃ y, h.Tracks w y := by
  obtain ⟨Y,ey⟩ := h.node_table
  let p := fun n a => ∃ i v, M.App w (M.succ n) i ∧ M.App Y i (M.op (M.succ n) v) ∧ M.App v n a
  have tot (n) (hn : M.E n M.N) : ∃ a, M.E a M.N ∧ p n a ∧ ∀ b, M.E b M.N → p n b → b = a := by
    obtain ⟨i,_,wi,un⟩ := pw.1.2 _ (h.ind.2 _ hn)
    obtain ⟨v,d,_⟩ := h.path_nodes pr pw wi
    have fv := h.space_iff.mp d.2.1
    obtain ⟨a,ha,va,uq⟩ := fv.2 _ hn
    refine ⟨a,ha,⟨i,v,wi,(ey _ _ _).mpr d,va⟩,?_⟩
    rintro b _ ⟨i',u,wi',e,ub⟩
    obtain rfl := un _ wi'
    exact uq _ (((h.node_unique ((ey _ _ _).mp e) d).2 n h.ord_next b).mp ub)
  obtain ⟨y,fy,ey'⟩ := h.function M.N M.N p (by unfold p; zf_form) tot
  refine ⟨y,h.space_iff.mpr fy,?_⟩
  intro n i a
  obtain ⟨v,d,prev⟩ := h.path_nodes pr pw a
  refine h.node_change d (h.space_iff.mpr fy) ?_
  intro m mn b
  have hm := (h.nat_props d.1).1 _ mn
  obtain ⟨c,_,mc,_⟩ := pw.1.2 _ (h.ind.2 _ hm)
  have e (r) (mr : M.App v m r) : M.App y m r :=
    (ey' _ _).mpr ⟨hm,(h.app_mem (h.space_iff.mp d.2.1) mr).2,
      c,v,mc,(ey _ _ _).mpr (prev m mn c mc),mr⟩
  refine ⟨e _,?_⟩
  intro mb
  obtain ⟨r,_,mr,_⟩ := (h.space_iff.mp d.2.1).2 _ hm
  exact h.app_unique fy (e _ mr) mb ▸ mr

theorem path_reads (pr : h.Pruned R X W j O) (rd : h.Reading A G R)
    (hx : M.E x h.tape)
    (pw : PathIn (M:=M) X W j x w) (tr : h.Tracks w y) :
    ∃ t, M.App R y (M.op x t) := by
  obtain ⟨r,t,rt⟩ := rd.exists_pair _ tr.1
  have eq : r = x := by
    apply h.fun_ext (h.space_iff.mp (rd.typed _ _ _ rt).2.1) (h.space_iff.mp hx)
    intro n hn b nb
    obtain ⟨i,_,wi,_⟩ := pw.1.2 _ hn
    obtain ⟨c,_,wc,_⟩ := pw.1.2 _ (h.ind.2 _ hn)
    obtain ⟨m,v,u,a,d,p,s⟩ := pr.close c x (pw.2.2 _ _ _ wi wc).2.1
    obtain ⟨e,same⟩ := h.node_unique (tr.2 _ _ wc) d
    subst m
    have q := (rd.continuous _ _ _ _ _ _ _ rt p (h.ind.2 _ hn) same).1
    exact (s _ h.ord_next _).mpr ((q n (h.succ.mpr (.inl h.ord_next)) b).mp nb)
  exact ⟨t,eq ▸ rt⟩

theorem windows_bound (win : h.Windows W) (hc : M.E a M.N) :
    ∃ m, M.E m M.N ∧ ∀ i, M.E i a → ∀ x y, M.E x h.tape → M.E y h.tape →
      M.Same m x y → M.App W i x → M.App W i y := by
  let p := fun a => ∃ m, M.E m M.N ∧ ∀ i, M.E i a → ∀ x y, M.E x h.tape → M.E y h.tape →
      M.Same m x y → M.App W i x → M.App W i y
  refine h.nat_ind p (by unfold p Same; zf_form) ⟨_,h.ind.1,fun _ e => (h.empty e).elim⟩ ?_ hc
  rintro i hi ⟨n,hn,wn⟩
  obtain ⟨l,hl,wl⟩ := win i hi
  obtain ⟨m,hm,nm,lm⟩ := h.take_max hn hl
  refine ⟨m,hm,?_⟩
  intro j e x y hx hy s
  rcases h.succ.mp e with ji|rfl
  · exact wn _ ji _ _ hx hy (same_cut s nm)
  exact wl _ _ hx hy (same_cut s lm)

end
end IU872.ZF.Ops.Model

