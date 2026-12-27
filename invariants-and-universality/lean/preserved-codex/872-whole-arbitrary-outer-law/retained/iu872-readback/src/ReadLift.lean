import ReadLimit

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {R X W : V}

theorem path_stable (win : h.Windows W) (hx : M.E x h.tape)
    (pw : PathIn (M:=M) X W j x w) (wn : M.App w n i) :
    ∃ m, M.E m M.N ∧ ∀ u v, M.E u h.tape → M.Same m x u →
      PathIn (M:=M) X W j u v → M.App v n i := by
  let p := fun n => ∀ i, M.App w n i → ∃ m, M.E m M.N ∧ ∀ u v, M.E u h.tape → M.Same m x u →
      PathIn (M:=M) X W j u v → M.App v n i
  have ok : p n := by
    refine h.nat_ind p (by unfold p Same PathIn IsFun; zf_form) ?_ ?_ (h.app_mem pw.1 wn).1
    · intro c zc
      obtain rfl := h.app_unique pw.1 zc pw.2.1
      exact ⟨_,h.ind.1,fun _ _ _ _ e => e.2.1⟩
    intro a ha ih c wc
    obtain ⟨b,_,wb,_⟩ := pw.1.2 _ ha
    obtain ⟨l,hl,eq⟩ := ih _ wb
    have hc := (h.app_mem pw.1 wc).2
    obtain ⟨k,hk,all⟩ := h.windows_bound win (h.ind.2 _ hc)
    obtain ⟨m,hm,lm,km⟩ := h.take_max hl hk
    refine ⟨m,hm,?_⟩
    intro u v hu s pv
    have vb := eq u v hu (same_cut s lm) pv
    obtain ⟨d,hd,vd,_⟩ := pv.1.2 _ (h.ind.2 _ ha)
    obtain ⟨bc,cx,lc⟩ := pw.2.2 _ _ _ wb wc
    obtain ⟨bd,du,ld⟩ := pv.2.2 _ _ _ vb vd
    have e : d = c := (h.succ.mp ((h.compare_nat hc hd).resolve_left fun cd =>
      ld _ cd bc (all _ h.ord_next _ _ hx hu (same_cut s km) cx))).resolve_left fun dc =>
      lc _ dc bd (all _ (h.succ.mpr (.inl dc)) _ _ hu hx (same_flip (same_cut s km)) du)
    exact e ▸ vd
  exact ok i wn

structure LocalRead (A G K F : V) : Prop where
  closed : h.ClosedIn K
  large : h.TapeLarge K
  function : M.IsFun F K h.tape
  correct : ∀ x t, M.App F x t → M.E x A ∧ M.App G x t
  continuous : ∀ x t n, M.App F x t → M.E n M.N → ∃ m, M.E m M.N ∧
    ∀ u v, M.App F u v → M.Same m x u → M.Same n t v

theorem read_local (rd : h.Reading A G R) (pr : h.Pruned R X W j O) :
    ∃ K F, h.LocalRead A G K F := by
  obtain ⟨K,ek⟩ := h.sep h.tape (fun t => ¬ M.E t O) (by zf_form)
  obtain ⟨Y,ey⟩ := h.node_table
  obtain ⟨F,sf,ef⟩ := h.graph K h.tape (fun x t =>
    ∃ w y, PathIn (M:=M) X W j x w ∧ (∀ n i, M.App w n i → M.App Y i (M.op n y)) ∧
      M.App R y (M.op x t)) (by unfold PathIn IsFun; zf_form)
  have cont (x t n) (xt : M.App F x t) (hn : M.E n M.N) :
      ∃ m, M.E m M.N ∧ ∀ u v, M.App F u v → M.Same m x u → M.Same n t v := by
    obtain ⟨kx,_,w,y,pw,tr,rt⟩ := (ef _ _).mp xt
    obtain ⟨i,_,wi,_⟩ := pw.1.2 _ hn
    obtain ⟨m,hm,s⟩ := h.path_stable pr.windows ((ek _).mp kx).1 pw wi
    refine ⟨m,hm,?_⟩
    intro u v uv xu
    obtain ⟨ku,_,w',y',pw',tr',rt'⟩ := (ef _ _).mp uv
    have wi' := s u w' ((ek _).mp ku).1 xu pw'
    have same := (h.node_unique ((ey _ _ _).mp (tr _ _ wi))
      ((ey _ _ _).mp (tr' _ _ wi'))).2
    exact same_cut (rd.continuous _ _ _ _ _ _ _ rt rt' hn same).2
      (fun _ e => h.succ.mpr (.inl e))
  have typed (x t) (xt : M.App F x t) := ((ef _ _).mp xt).2.1
  obtain ⟨so,opn,k,hk,big⟩ := pr.positive
  refine ⟨K,F,⟨fun _ e => ((ek _).mp e).1,?_⟩,⟨k,hk,?_⟩,⟨?_,?_⟩,?_,cont⟩
  · intro x hx no
    have xo := Classical.byContradiction fun a => no ((ek _).mpr ⟨hx,a⟩)
    obtain ⟨n,hn,w⟩ := h.whole_eventual (O:=O) ⟨so,opn⟩ xo
    exact ⟨n,hn,fun _ hu s e => ((ek _).mp e).2 (w _ (fun _ v => v) _ hu s)⟩
  · intro P cp
    obtain ⟨x,hx,xo,np⟩ := big _ cp
    exact ⟨x,hx,(ek _).mpr ⟨hx,xo⟩,np⟩
  · intro a ha
    exact h.prod_iff.mp (sf a ha)
  · intro x kx
    obtain ⟨hx,no⟩ := (ek _).mp kx
    obtain ⟨w,pw⟩ := h.path_exists pr hx no
    obtain ⟨y,tr⟩ := h.path_limit pr pw
    obtain ⟨t,rt⟩ := h.path_reads pr rd hx pw tr
    have ht := (rd.typed _ _ _ rt).2.2.1
    have xt := (ef _ _).mpr ⟨kx,ht,w,y,pw,fun _ _ e => (ey _ _ _).mpr (tr.2 _ _ e),rt⟩
    refine ⟨t,ht,xt,?_⟩
    intro v xv
    apply h.fun_ext (h.space_iff.mp (typed _ _ xv)) (h.space_iff.mp ht)
    intro i hi b ib
    obtain ⟨m,_,s⟩ := cont _ _ _ xv (h.ind.2 _ hi)
    exact (s _ _ xt (fun _ _ _ => Iff.rfl) _ h.ord_next _).mp ib
  · intro x t xt
    obtain ⟨_,_,_,_,_,_,rt⟩ := (ef _ _).mp xt
    exact (rd.typed _ _ _ rt).2.2.2

end
end IU872.ZF.Ops.Model

