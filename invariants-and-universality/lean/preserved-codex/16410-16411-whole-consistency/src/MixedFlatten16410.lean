import PairCompose16410

/-! Mixed columns and within-factor columns give the very same
rational tests. No separation hypothesis is needed on either factor. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {C L R U : GroupCode M}
variable {Q f g p v d e B F x y a b : M.obj}

theorem PairGraph.left (P : PairGraph U Q L.carrier R.carrier p v d e B F)
    (i : Embedding L U p) (hx : M.mem x L.carrier) (hy : M.mem y L.carrier)
    {q : Radius M} (h : q.small d x y) : q.small F (M.app p x) (M.app p y) :=
  (P.read _ _ (i.1.1.2 _ hx).1 (i.1.1.2 _ hy).1 _).mpr
    (paired_budget_left_edge P.product i hx hy q h)

theorem PairGraph.right (P : PairGraph U Q L.carrier R.carrier p v d e B F)
    (i : Embedding R U v) (hx : M.mem x R.carrier) (hy : M.mem y R.carrier)
    {q : Radius M} (h : q.small e x y) : q.small F (M.app v x) (M.app v y) :=
  (P.read _ _ (i.1.1.2 _ hx).1 (i.1.1.2 _ hy).1 _).mpr
    (paired_budget_right_edge P.product i hx hy q h)

theorem PairGraph.split_both (P : PairGraph U Q L.carrier R.carrier p v d e M.empty F)
    (iL : Embedding L U p) (iR : Embedding R U v) (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hx : M.mem x L.carrier) (hy : M.mem y R.carrier) {q : Radius M}
    (w : TwoRows C L R U f g p v d e x y q) :
    q.small F (M.app p x) (M.app v y) ∧ q.small F (M.app v y) (M.app p x) := by
  obtain ⟨c,z,_,hc,hz,_,⟨a,b,u,sum,le,h1,h2⟩,left,right⟩ := w
  have xi := (iL.1.1.2 _ hx).1
  have yi := (iR.1.1.2 _ hy).1
  have ci := (iL.1.1.2 _ hc).1
  have zi := (iR.1.1.2 _ hz).1
  have ii := (iR.1.1.2 _ R.unit_mem).1
  have forw := P.compose xi ci ii zi sum (P.left iL hx hc h1) (P.right iR R.unit_mem hz h2)
  have back := P.compose ci xi zi ii sum (P.left iL hc hx (DL.symm _ _ hx hc a h1))
    (P.right iR hz R.unit_mem (DR.symm _ _ R.unit_mem hz b h2))
  rw [left,right] at forw back
  exact ⟨P.upper xi yi le forw,P.upper yi xi le back⟩

theorem decode_embedded {A H i j D : M.obj} (I : M.Map i A U.carrier) (J : M.Map j H U.carrier)
    (q : Radius M) (h : EmbeddedCut M A H i j D x y q.num q.den) :
    ∃ u w, M.mem u A ∧ M.mem w H ∧ M.app i u = x ∧ M.app j w = y ∧ q.small D u w := by
  obtain ⟨u,w,hu,hw,iu,jw,k⟩ := h
  exact ⟨u,w,hu,hw,map_at I iu,map_at J jw,(cut_test_iff _ _ _ _).mp k⟩

theorem no_empty_edge {A H i j n m : M.obj} :
    ¬ EmbeddedCut M A H i j M.empty x y n m := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,bad⟩
  exact M.laws.empty_spec _ bad

theorem flatten_paired_tests {J : M.obj}
    (G : PairGraph U Q L.carrier R.carrier p v d e B J)
    (P : PairGraph U Q L.carrier R.carrier p v d e M.empty F)
    (iL : Embedding L U p) (iR : Embedding R U v)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (split : ∀ x y, M.mem x L.carrier → M.mem y R.carrier → ∀ q : Radius M,
        q.small B x y → TwoRows C L R U f g p v d e x y q)
    (hx : M.mem x U.carrier) (hy : M.mem y U.carrier) (q : Radius M) :
    q.small J x y ↔ q.small F x y := by
  constructor
  · apply G.compare P _ hx hy q
    intro i j hi hj u row
    obtain ⟨_,_,code,_,k⟩ := row
    obtain ⟨rfl,rfl⟩ := ordered_inj code
    rcases k with k|k|k|k
    · obtain ⟨_,_,ha,hb,rfl,rfl,t⟩ := decode_embedded iL.1.1 iL.1.1 u k
      exact P.left iL ha hb t
    · obtain ⟨_,_,ha,hb,rfl,rfl,t⟩ := decode_embedded iR.1.1 iR.1.1 u k
      exact P.right iR ha hb t
    · obtain ⟨_,_,ha,hb,rfl,rfl,t⟩ := decode_embedded iL.1.1 iR.1.1 u k
      exact (P.split_both iL iR DL DR ha hb (split _ _ ha hb _ t)).1
    · obtain ⟨_,_,ha,hb,rfl,rfl,t⟩ := decode_embedded iL.1.1 iR.1.1 u k
      exact (P.split_both iL iR DL DR ha hb (split _ _ ha hb _ t)).2
  · apply P.compare G _ hx hy q
    intro i j hi hj u row
    obtain ⟨a,b,code,valid,k⟩ := row
    apply (G.read _ _ hi hj _).mpr
    refine paired_budget_one_row U G.product hi hj u ⟨a,b,code,valid,?_⟩
    rcases k with k|k|k|k
    · exact .inl k
    · exact .inr (.inl k)
    · exact (no_empty_edge k).elim
    · exact (no_empty_edge k).elim

theorem flatten_graphs (jL : Embedding C L f) (jR : Embedding C R g)
    (iL : Embedding L U p) (iR : Embedding R U v) (square : CommonImage C f g p v)
    (DL : MetricCuts L d) (DR : MetricCuts R e) (same : Agrees M C.carrier d e f g) :
    ∃ B Q J F,
      (∀ x y, M.mem x L.carrier → M.mem y R.carrier → ∀ q : Radius M,
        q.small B x y ↔ Witness M C.carrier d e f g x y q) ∧
      PairGraph U Q L.carrier R.carrier p v d e B J ∧
      PairGraph U Q L.carrier R.carrier p v d e M.empty F ∧
      ∀ x y, M.mem x U.carrier → M.mem y U.carrier → ∀ q : Radius M, q.small J x y ↔ q.small F x y := by
  obtain ⟨B,read,split⟩ := split_mixed_cut_graph jL jR iL iR square DL DR same
  obtain ⟨Q,hQ⟩ := M.cartesian M.omega M.omega
  obtain ⟨_,J,_,_,jr⟩ := paired_budget_graph U Q L.carrier R.carrier p v d e B hQ
  obtain ⟨_,F,_,_,fr⟩ := paired_budget_graph U Q L.carrier R.carrier p v d e M.empty hQ
  exact ⟨B,Q,J,F,read,⟨hQ,jr⟩,⟨hQ,fr⟩,
    fun _ _ => flatten_paired_tests ⟨hQ,jr⟩ ⟨hQ,fr⟩ iL iR DL DR split⟩
end IU16410.DouchaMixed
