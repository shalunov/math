import ClosedActions16412

/-! Copy an action of any countable coded subgroup into the closed set,
leaving its prescribed part unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {X Y U A B q f g D C : M.obj}

theorem graph_size (h : M.Map f A B) : M.AtMost f A := by
  obtain ⟨t,ht⟩ := M.relate f A (M.env f)
    (fun s => ∃ y, s 0 = M.ordered (s 1) y ∧ M.atPair (s 2) (s 1) y) (by sets16410)
  change M.Rel f A t (fun z x => ∃ y, z = M.ordered x y ∧ M.atPair f x y) at ht
  apply disjoint_codes ht
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := h.1 _ hp
    exact ⟨x,hx,_,rfl,hp⟩
  · rintro _ _ i _ _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact congrArg (M.ordered i) ((map_at h ha).symm.trans (map_at h hb))

theorem pull_graph (hf : M.Map f A B) (hg : M.Map g B C) :
    ∃ t, M.Map t A C ∧ ∀ x, M.mem x A → M.app t x = M.app g (M.app f x) := by
  obtain ⟨r,hr⟩ := M.relate A C (push f (M.env g))
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) y (s 1)) (by sets16410)
  obtain ⟨t,ht,h⟩ := select hr fun _ hx =>
    ⟨_,(hg.2 _ (hf.2 _ hx).1).1,_,(hf.2 _ hx).2,(hg.2 _ (hf.2 _ hx).1).2⟩
  refine ⟨t,ht,?_⟩
  intro x hx
  obtain ⟨y,hy,hz⟩ := h _ hx
  have e : M.app f x = y := map_at hf hy
  rw [e]
  exact (map_at hg hz).symm

theorem Closed.realize (h : Closed P X Y U) (s : Symmetric P) (a : Action G P B q)
    (hc : M.AtMost B M.omega) (A : M.obj) (pin : ∀ x, M.mem x A → M.mem (M.app q x) U) :
    ∃ r, Action G P B r ∧ Values M r U ∧ ∀ x, M.mem x B → M.mem x A → M.app r x = M.app q x := by
  obtain ⟨f,hf,inj⟩ := hc
  obtain ⟨t,ht⟩ := M.relate M.omega P.carrier (push f (M.env q))
    (fun v => ∀ x, M.atPair (v 2) x (v 0) → M.atPair (v 3) x (v 1)) (by sets16410)
  change M.Rel M.omega P.carrier t (fun i y => ∀ x, M.atPair f x i → M.atPair q x y) at ht
  have total (i) (_ : M.mem i M.omega) : ∃ y, M.mem y P.carrier ∧
      ∀ x, M.atPair f x i → M.atPair q x y := by
    by_cases e : ∃ x, M.atPair f x i
    · obtain ⟨x,hx⟩ := e
      have m := (pair_domain hf hx).1
      refine ⟨_,(a.graph.2 _ m).1,?_⟩
      intro z hz
      have eq := inj _ _ (pair_domain hf hz).1 m ((map_at hf hz).trans (map_at hf hx).symm)
      subst z
      exact (a.graph.2 _ m).2
    · exact ⟨_,P.unit_mem,fun x hx => False.elim (e ⟨x,hx⟩)⟩
  obtain ⟨v,hv,ev⟩ := select ht total
  have entry {x i} (e : M.atPair f x i) : M.atPair v i (M.app q x) := by
    have m := (pair_domain hf e).2
    rw [map_at a.graph (ev _ m _ e)]
    exact (hv.2 _ m).2
  obtain ⟨L,hL⟩ := M.relate X M.omega (push f (M.env G.mul))
    (fun v => ∃ i j x y z, v 0 = M.ordered i j ∧ M.atPair (v 2) x i ∧
      M.atPair (v 2) y j ∧ M.atPair (v 2) z (v 1) ∧ MulAt M (v 3) x y z)
    (by unfold MulAt; sets16410)
  obtain ⟨R,hR⟩ := M.relate M.omega M.omega (M.env f)
    (fun v => ∃ x y, M.atPair (v 2) x (v 0) ∧ M.atPair (v 2) y (v 1) ∧ ¬ x = y)
    (by sets16410)
  obtain ⟨C,hC⟩ := M.cut v (push A (M.env f))
    (fun v => ∃ i y x, v 0 = M.ordered i y ∧ M.mem x (v 1) ∧ M.atPair (v 2) x i)
    (by sets16410)
  have cv : M.sub C v := fun _ e => ((hC _).mp e).1
  have vals : Values M C U := by
    intro i y e
    obtain ⟨m,j,z,x,eq,hx,ex⟩ := (hC _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    have ey := map_at a.graph (ev _ (pair_domain hf ex).2 _ ex)
    have ey' : M.app v i = y := map_at hv m
    rw [← ey',← ey]
    exact pin _ hx
  have fit : Fits M P.mul M.K L R C v := by
    refine ⟨cv,?_,?_⟩
    · rintro _ i j k rfl e
      obtain ⟨m,n⟩ := rel_dom hL e
      obtain ⟨i',j',x,y,z,ep,ex,ey,ez,em⟩ := (hL.2 _ _ m n).mp e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ep
      have hx := (pair_domain hf ex).1
      have hy := (pair_domain hf ey).1
      refine ⟨_,_,_,entry ex,entry ey,entry ez,?_⟩
      rw [← prod_unique G em,a.mul _ _ hx hy]
      exact prod_graph P (a.graph.2 _ hx).1 (a.graph.2 _ hy).1
    · intro i j e
      obtain ⟨m,n⟩ := rel_dom hR e
      obtain ⟨x,y,ex,ey,ne⟩ := (hR.2 _ _ m n).mp e
      have hx := (pair_domain hf ex).1
      have hy := (pair_domain hf ey).1
      exact ⟨_,_,entry ex,entry ey,fun _ _ hz u b => ne (a.free _ _ _ hx hy hz
        ((map_at (a.perm s hx).map u).trans (map_at (a.perm s hy).map b).symm))⟩
  obtain ⟨w,hw,hwf,uw⟩ := h.copy L R C v (fun _ e => (h.triples _).mpr (hL.1 _ e))
    (fun _ e => (h.pairs _).mpr (hR.1 _ e)) hv fit (subsmall (M := M) cv (graph_size hv)) vals
  obtain ⟨r,hr,er⟩ := pull_graph hf hw
  have ew (x) (hx : M.mem x B) : M.atPair w (M.app f x) (M.app r x) := by
    rw [er _ hx]
    exact (hw.2 _ (hf.2 _ hx).1).2
  have mul (x y) (hx : M.mem x B) (hy : M.mem y B) :
      M.app r (G.prod x y) = P.prod (M.app r x) (M.app r y) := by
    have hz := a.sub.2.2.2 _ _ hx hy
    have el := (hL.2 _ _ ((h.pairs _).mpr ⟨_,_,(hf.2 _ hx).1,(hf.2 _ hy).1,rfl⟩)
      (hf.2 _ hz).1).mpr ⟨_,_,_,_,_,rfl,(hf.2 _ hx).2,(hf.2 _ hy).2,(hf.2 _ hz).2,
        prod_graph G (a.sub.1 _ hx) (a.sub.1 _ hy)⟩
    obtain ⟨l,m,n,b,c,d,k⟩ := hwf.2.1 _ _ _ _ rfl el
    rw [er _ hx,er _ hy,er _ hz,map_at hw b,map_at hw c,map_at hw d]
    exact (prod_unique P k).symm
  refine ⟨r,⟨a.sub,hr,?_,mul,?_⟩,?_,?_⟩
  · have hx := a.sub.2.1
    have hy := (hr.2 _ hx).1
    apply cancel_left P hy P.unit_mem hy
    have e : G.prod G.id G.id = G.id := (G.unit_law _ G.unit_mem).1
    rw [← mul _ _ hx hx,e]
    exact (P.unit_law _ hy).2.symm
  · intro x y z hx hy hz eq
    by_contra ne
    have e := (hR.2 _ _ (hf.2 _ hx).1 (hf.2 _ hy).1).mpr ⟨_,_,(hf.2 _ hx).2,(hf.2 _ hy).2,ne⟩
    obtain ⟨l,m,b,c,d⟩ := hwf.2.2 _ _ e
    have bl := (er _ hx).trans (map_at hw b)
    have cm := (er _ hy).trans (map_at hw c)
    subst l m
    apply d _ _ hz (((s.perms _).mp (hr.2 _ hx).1).entry hz)
    rw [eq]
    exact ((s.perms _).mp (hr.2 _ hy).1).entry hz
  · intro x y e
    rw [← map_at hr e]
    exact uw _ _ (ew _ (pair_domain hr e).1)
  · intro x hx ha
    rw [er _ hx]
    exact map_at hw (hwf.1 _ ((hC _).mpr ⟨entry (hf.2 _ hx).2,_,_,_,rfl,ha,(hf.2 _ hx).2⟩))

end IU16410.Spectrum
