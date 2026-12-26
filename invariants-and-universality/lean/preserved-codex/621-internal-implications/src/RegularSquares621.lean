import Regular621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} [iu : IU611.ZF M] {P R Q q k E S : M.obj}

theorem ZF.squareBP (h : ZF M) (ad : IU611.AD M) (P R : M.obj) (pp : Perfect M P) :
    BP M P R := by
  obtain ⟨D,f,L,s,a⟩ := h.perfectSquares.coding h P pp
  obtain ⟨A,e⟩ := h.sep (Cantor M) (P := fun x => M.mem (IU611.get M f x) R)
    (fun C _ v => ((C.cn f).get (Ctx.val v)).memV (C.cn R))
  obtain ⟨t,dt,eq⟩ := h.regular ad A
  let U := fun (_ x y : M.obj) => ∃ z v, M.atPair f z v ∧ v = M.ordered x y ∧ ResidualAt M A z
  have du : D3 M U := by
    intro C _ x y _ hx hy
    unfold U
    apply Ctx.ex
    apply Ctx.ex
    have v := Ctx.lift C.head
    have w := C.next.head
    exact Ctx.conj (Ctx.edge h (Ctx.const _ _) v w)
      (Ctx.conj (Ctx.orderedEq h w (Ctx.lift (Ctx.lift hx)) (Ctx.lift (Ctx.lift hy)))
        (residualDef A _ _ v))
  obtain ⟨G,_,og⟩ := h.relations M.omega (Cantor M) du
  obtain ⟨F,mf,ev⟩ := h.relations M.omega (Cantor M) (h.imageMiss f t)
  refine ⟨M.app G M.empty,F,?_,⟨mf,?_⟩,?_⟩
  · intro x y hx hy o
    obtain ⟨z,v,p,rfl,r⟩ := (og _ h.zero _ _ (pp.1 _ hx) (pp.1 _ hy)).mp o
    obtain ⟨hz,ez⟩ := h.map_eval a.chart.map p
    obtain ⟨m,hm,c⟩ := r.openAt
    obtain ⟨n,hn,op⟩ := a.chart.op _ _ _ _ hz ez hm
    refine ⟨n,hn,?_⟩
    intro l r hl hr xl yr
    obtain ⟨w,hw,zw,u⟩ := op _ _ hl hr xl yr
    exact (og _ h.zero _ _ (pp.1 _ hl) (pp.1 _ hr)).mpr ⟨w,_,(a.chart.map.2 _ hw).2,u,c _ zw⟩
  · intro i hi
    apply a.push h _ (dt.2 _ hi)
    intro x y hx hy v
    obtain ⟨w,z,e',e'',l,u,no⟩ := (ev _ hi _ _ (pp.1 _ hx) (pp.1 _ hy)).mp v
    obtain ⟨hw,ew⟩ := h.map_eval a.chart.map e'
    exact ⟨w,hw,ew.trans e'',fun p => no ((h.map_eval dt.1 u).2 ▸ p)⟩
  · intro x y hx hy free
    obtain ⟨z,hz,ez⟩ := a.onto _ ((a.square.pair h).mpr ⟨hx,hy⟩)
    have meet : Meets M t z := by
      intro i hi
      exact Classical.byContradiction fun no => free i hi
        ((ev _ hi _ _ (pp.1 _ hx) (pp.1 _ hy)).mpr
          ⟨z,_,(a.chart.map.2 _ hz).2,ez,_,(dt.1.2 _ hi).2,no⟩)
    have g : M.atPair R x y ↔ ResidualAt M A z := by
      rw [← eq z hz meet,e z,IU611.getMap a.chart.map hz,ez]
      exact ⟨fun v => ⟨hz,v⟩,And.right⟩
    refine g.trans (Iff.trans ?_ (og _ h.zero _ _ (pp.1 _ hx) (pp.1 _ hy)).symm)
    refine ⟨fun v => ⟨z,_,(a.chart.map.2 _ hz).2,ez,v⟩,?_⟩
    rintro ⟨w,_,p,u,v⟩
    obtain ⟨hw,ew⟩ := h.map_eval a.chart.map p
    exact a.inj _ _ hw hz (ew.trans (u.trans ez.symm)) ▸ v

theorem orderedAD (ad : IU611.AD M) (zero : QuotientZero M q) : Ordered M q :=
  orderedOfBP zero (fun r => (from611 M).squareBP ad _ r (from611 M).perfect)

/-- Printed (1) implies (2) on the actual internal sequences, using
only AD. The proof calls the classifier assumption on just one row. -/
theorem Rows.omitAD (hr : Rows M k E) (ad : IU611.AD M)
    (zero : QuotientZero M q) (hs : Family M k E S)
    (one : Classifiable M k E) : ¬ M.AtMost q S :=
  hr.omitBP zero hs (fun r => (from611 M).squareBP ad _ r (from611 M).perfect) one

end IU621
