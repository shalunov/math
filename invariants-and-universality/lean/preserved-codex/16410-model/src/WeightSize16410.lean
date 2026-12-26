import Square16410

/-! Exact size of a first-countable Hausdorff group of prescribed
uncountable weight closed under countable powers. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u
variable {M : ZFCModel.{u}} {G : GroupCode M} {t k : M.obj}

theorem ZFCModel.ord_compare {a b : M.obj} (ha : M.Ordinal a) (hb : M.Ordinal b) :
    M.sub b a ∨ M.mem a b := by
  by_cases s : M.sub b a
  · exact .inl s
  right
  have diff {u v : M.obj} (h : M.Ordinal u) (o : M.Ordinal v) (n : ¬M.sub v u) :
      ∃ x, M.mem x v ∧ ¬M.mem x u ∧ M.sub x u := by
    obtain ⟨D,d⟩ := M.cut v (M.env u) (fun z => ¬M.mem (z 0) (z 1)) (by sets16410)
    have ne : D ≠ M.empty := by
      intro eq
      apply n
      intro x hx
      exact Classical.byContradiction fun p => nonempty_set ((d x).mpr ⟨hx,p⟩) eq
    obtain ⟨x,hx,min⟩ := M.laws.foundation _ ne
    obtain ⟨m,p⟩ := (d _).mp hx
    exact ⟨x,m,p,fun y hy => Classical.byContradiction fun q =>
      min y hy ((d y).mpr ⟨o.1 _ m _ hy,q⟩)⟩
  obtain ⟨x,hx,p,sub⟩ := diff ha hb s
  suffices h : M.sub a x by
    have e := M.laws.ext a x fun y => ⟨h y,sub y⟩
    exact e.symm ▸ hx
  apply Classical.byContradiction
  intro n
  obtain ⟨y,hy,q,t⟩ := diff (ord_mem hb hx) ha n
  have yx : M.sub x y := by
    intro z hz
    rcases ha.2.2 _ _ (sub _ hz) hy with e|e|e
    · exact (q (e ▸ hz)).elim
    · exact e
    · exact (q (hb.2.1 _ hx _ hz _ e)).elim
  have e := M.laws.ext x y fun z => ⟨yx z,t z⟩
  exact p (e.symm ▸ hy)

theorem ZFCModel.below_cardinal {A : M.obj} (hk : M.Card k) (n : ¬M.AtMost k A) :
    ∃ a, M.Card a ∧ M.mem a k ∧ M.AtMost A a := by
  obtain ⟨b,hb,e⟩ := M.laws.choice A
  obtain ⟨a,ca,f,_⟩ := initial hb
  rcases ord_compare ca.1 hk.1 with u|u
  · exact (n (ZFCModel.trans (sub_bound u) (ZFCModel.trans (sym_bound f) (sym_bound e)))).elim
  · exact ⟨a,ca,u,ZFCModel.trans (small_of_equinum e) (small_of_equinum f)⟩

/-- Choose all the local bases in the model. A relation from the public
first-countability clause may contain junk away from the valid sections,
so restrict each graph to the internal product before selecting it. -/
theorem local_bases (h : MetrizableSIN G t) :
    ∃ F Y, M.Map F G.carrier Y ∧ ∀ x, M.mem x G.carrier →
      ∀ U, M.mem U t → M.mem x U → Refines M t (M.app F x) M.omega x U := by
  obtain ⟨C,hC⟩ := M.cartesian G.carrier M.omega
  obtain ⟨r,hr⟩ := M.relate G.carrier (M.power C) (push t (M.env M.omega))
    (fun s => ∀ U, M.mem U (s 2) → M.mem (s 0) U →
      ∃ i V, M.mem i (s 3) ∧ M.mem V (s 2) ∧ M.mem (s 0) V ∧ M.sub V U ∧
        ∀ y, M.mem y V ↔ M.atPair (s 1) y i) (by sets16410)
  change M.Rel G.carrier (M.power C) r (fun x R => ∀ U, M.mem U t → M.mem x U →
    Refines M t R M.omega x U) at hr
  obtain ⟨F,hF,e⟩ := select hr fun x hx => by
    obtain ⟨R,hR⟩ := h.firstCountable _ hx
    obtain ⟨S,hS⟩ := M.cut C (M.env R) (fun s => M.mem (s 0) (s 1)) (by sets16410)
    refine ⟨S,(M.laws.power_spec _ _).mpr (fun _ p => ((hS _).mp p).1),?_⟩
    intro U hu xu
    obtain ⟨i,V,hi,hv,xv,v,b⟩ := hR U hu xu
    refine ⟨i,V,hi,hv,xv,v,?_⟩
    intro y
    exact ⟨fun hy => (hS _).mpr ⟨(hC _).mpr ⟨y,i,h.subsets V hv y hy,hi,rfl⟩,(b _).mp hy⟩,
      fun p => (b _).mpr ((hS _).mp p).2⟩
  exact ⟨F,_,hF,e⟩

theorem weight_of_size (h : MetrizableSIN G t) (hk : M.InfiniteCard k)
    (hs : M.AtMost G.carrier k) : WeightLE G t k := by
  obtain ⟨F,_,hF,e⟩ := local_bases h
  obtain ⟨C,hC⟩ := M.cartesian G.carrier M.omega
  obtain ⟨A,hA⟩ := M.cartesian k k
  have low : M.sub M.omega k :=
    hk.2.elim (fun t => t.symm ▸ (show M.sub M.omega M.omega from fun _ p => p))
      (hk.1.1.1 _)
  obtain ⟨j,hj,inj⟩ := ZFCModel.trans (product_bound hC hA hs (sub_bound low)) (square hk hA)
  obtain ⟨P,hP⟩ := M.cartesian G.carrier k
  obtain ⟨b,hb⟩ := M.cut P (push F (M.env j))
    (fun s => ∃ x i a R y l, s 0 = M.ordered y l ∧ a = M.ordered x i ∧
      M.atPair (s 2) a l ∧ M.atPair (s 1) x R ∧ M.atPair R y i) (by sets16410)
  refine ⟨b,?_⟩
  intro U hu x hx xu
  obtain ⟨i,V,hi,hv,xv,v,c⟩ := e _ hx _ hu xu
  have dom := (hC _).mpr ⟨x,i,hx,hi,rfl⟩
  obtain ⟨hl,p⟩ := hj.2 _ dom
  refine ⟨_,V,hl,hv,xv,v,?_⟩
  intro y
  constructor
  · intro hy
    exact (hb _).mpr ⟨(hP _).mpr ⟨y,_,h.subsets _ hv _ hy,hl,rfl⟩,x,i,_,_,y,_,rfl,rfl,
      p,(hF.2 _ hx).2,(c _).mp hy⟩
  · intro hy
    obtain ⟨_,z,n,a,R,y',l,eq,ea,q,t,u⟩ := (hb _).mp hy
    obtain ⟨ey,el⟩ := ordered_inj (M := M) eq
    subst y' l
    have da := inj _ _ dom (pair_domain hj q).1 (map_at hj q).symm
    obtain ⟨ex,ei⟩ := ordered_inj (M := M) (da.trans ea)
    subst z n
    apply (c y).mpr
    have v : M.app F x = R := map_at hF t
    rw [v]
    exact u

theorem cardinal_of_weight (h : MetrizableSIN G t) (w : WeightEq G t k)
    (hk : M.InfiniteCard k) (hu : M.mem M.omega k) (hc : M.CountablePower k) :
    M.Equinum G.carrier k := by
  apply antisymm (metrizable_closed_size h w.1 hc)
  apply Classical.byContradiction
  intro n
  obtain ⟨a,ca,ha,le⟩ := below_cardinal hk.1 n
  rcases hk.1.1.2.2 _ _ ha hu with t|t|t
  · exact w.2 _ ca ha (weight_of_size h ⟨ca,.inl t⟩ le)
  · exact w.2 _ M.omega_card hu (weight_of_size h ⟨M.omega_card,.inl rfl⟩
      (ZFCModel.trans le (sub_bound (M.omega_ord.1 _ t))))
  · exact w.2 _ ca ha (weight_of_size h ⟨ca,.inr t⟩ le)

end IU16410
