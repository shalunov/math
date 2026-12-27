import ReverseCost1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {b p d : M.obj}

def CutGraph (b p d : M.obj) := ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
  ∀ q : Radius M, q.small d x y ↔ SymWordCut G b p x y q

theorem open_if_local {W : M.obj} (a : GroupTopology G t)
    (loc : ∀ x, M.mem x W → ∃ U, M.mem U t ∧ M.mem x U ∧ M.sub U W) :
    M.mem W t := by
  obtain ⟨F,h⟩ := M.cut t (M.env W) (fun s => M.sub (s 0) (s 1)) (by sets16410)
  have eq : W = M.sUnion F := by
    apply M.laws.ext
    intro x
    rw [M.laws.union_spec]
    constructor
    · intro hx
      obtain ⟨U,u,v,w⟩ := loc _ hx
      exact ⟨U,(h _).mpr ⟨u,w⟩,v⟩
    · rintro ⟨U,u,v⟩
      exact ((h _).mp u).2 _ v
  exact eq.symm ▸ a.unions F (fun _ hu => ((h _).mp hu).1)

/-- Continuity provides both orientations of a short edge near each x. -/
theorem short_edges {x : M.obj} (a : GroupTopology G t) (B : LeftBasis G t b)
    (D : DyadicDenominators M p) (hx : M.mem x G.carrier) (q : Radius M) :
    ∃ U, M.mem U t ∧ M.mem x U ∧ ∀ y, M.mem y U → SymWordCut G b p x y q := by
  obtain ⟨i,hi,_,_,lt⟩ := dyadic_radius_coinitial D M.laws.infinity.1.1 q
  have xx : G.prod (G.inverse x) x = G.id := (G.inv_law _ hx).1
  obtain ⟨V,W,hv,hw,iv,xw,m⟩ := a.mul _ _ (inverse_mem G hx) hx _
    (B.map.2 _ hi).1 (xx.symm ▸ B.unit _ hi)
  obtain ⟨A,ha,xa,v⟩ := a.inv _ hx _ hv iv
  obtain ⟨U,hu,xu,ua,uw⟩ := common G a ha hw xa xw
  refine ⟨U,hu,xu,fun y hy => ?_⟩
  have yg := a.subsets _ hu _ hy
  exact ⟨one_edge G B D hi (product_mem G (inverse_mem G hx) yg) (m _ _ iv (uw _ hy)) lt,
    one_edge G B D hi (product_mem G (inverse_mem G yg) hx) (m _ _ (v y (ua _ hy)) xw) lt⟩

theorem balls_open (a : GroupTopology G t) (B : LeftBasis G t b)
    (D : DyadicDenominators M p) (read : CutGraph G b p d)
    {x : M.obj} (hx : M.mem x G.carrier) (q : Radius M) :
    ∃ U, M.mem U t ∧ ∀ y, M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y := by
  obtain ⟨U,u⟩ := M.cut G.carrier (push x (push d (M.env (M.ordered q.num q.den))))
    (fun s => ∃ k, k = M.ordered (s 1) (s 0) ∧ M.atPair (s 2) k (s 3)) (by sets16410)
  have c (y) : M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y :=
    (u y).trans (and_congr_right' ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩)
  refine ⟨U,open_if_local G a ?_,c⟩
  intro y yu
  obtain ⟨hy,xy⟩ := (c y).mp yu
  obtain ⟨r,le,lt,cut⟩ := symmetric_word_cut_rounded G q ((read x y hx hy q).mp xy)
  obtain ⟨s,w,sum,bound⟩ := radius_positive_slack q r le lt
  obtain ⟨V,hv,yv,short⟩ := short_edges G a B D hy s
  refine ⟨V,hv,yv,fun z zv => ?_⟩
  have hz := a.subsets _ hv _ zv
  exact (c z).mpr ⟨hz,(read _ _ hx hz q).mpr (symmetric_word_cut_upper G w q bound
    (left_triangle G hx hy hz sum cut (short z zv)))⟩

theorem small_inside (a : GroupTopology G t) (B : LeftBasis G t b)
    (D : DyadicDenominators M p) (read : CutGraph G b p d)
    {x U : M.obj} (hx : M.mem x G.carrier) (hu : M.mem U t) (xu : M.mem x U) :
    ∃ i, ∃ hi : M.mem i M.omega, ∀ y, M.mem y G.carrier →
      (dyadicRadius D i hi).small d x y → M.mem y U := by
  have e : G.prod x G.id = x := (G.unit_law _ hx).2
  obtain ⟨V,W,_,hw,xv,ew,m⟩ := a.mul _ _ hx G.unit_mem _ hu (e.symm ▸ xu)
  obtain ⟨i,hi,c⟩ := B.basis W ⟨hw,ew⟩
  refine ⟨i,hi,fun y hy h => ?_⟩
  have diff := contracts_cut G B D hi ((read _ _ hx hy _).mp h).1
  have eq : G.prod x (difference G x y) = y := by
    change M.productAt G.mul x (M.productAt G.mul (M.app G.inv x) y) = y
    rw [← G.assoc _ _ _ hx (G.unary.2 _ hx).1 hy,(G.inv_law _ hx).2,(G.unit_law _ hy).1]
  exact eq ▸ m _ _ xv (c _ diff)

end IU1796.Ground
