import SignedClosure16410

/-! Strict cuts and reversal on the within-factor path graph.
Preservation of strict slack uses finite cardinal cancellation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {U L R : GroupCode M}
variable {Q f g d e F x y : M.obj}

theorem price_strict_left {a b c s t : Radius M} (le : a.le b) (no : ¬b.le a)
    (u : a.sum c s) (v : b.sum c t) : s.le t ∧ ¬ t.le s := by
  refine ⟨price_mono_left le u v,?_⟩
  intro bad
  obtain ⟨_,_,_,_,w,p,fa,fb,fc,ma,mb,mc⟩ := price_three a b c
  obtain ⟨_,fx,x⟩ := finite_tagged_sum fa fc
  obtain ⟨_,fy,y⟩ := finite_tagged_sum fb fc
  have h := token_mass_reflect_order fy fx (price_add fb fc mb mc y v)
    (price_add fa fc ma mc x u) bad
  exact no (token_mass_monotone w p mb ma (tagged_cancel_common_right fb fa fc y x h))

theorem price_swap {a b s t : Radius M} (u : a.sum b s) (v : b.sum a t) : s.le t := by
  obtain ⟨_,_,_,_,w,p,fa,fb,_,ma,mb,_⟩ := price_three a b a
  obtain ⟨_,_,x⟩ := finite_tagged_sum fa fb
  obtain ⟨_,_,y⟩ := finite_tagged_sum fb fa
  exact token_mass_monotone w p (price_add fa fb ma mb x u) (price_add fb fa mb ma y v)
    (small_of_equinum (tagged_swap_card x y))

def InnerCut (M : ZFCModel.{0}) (F w z pair cost : M.obj) : Prop :=
  ∃ x y a b i j, pair = M.ordered x y ∧ cost = M.ordered a b ∧ IsRadius M w z i j ∧
    Compare M i j a b ∧ ¬ Compare M a b i j ∧ CutTest M F x y i j

theorem dInnerCut (M : ZFCModel.{0}) (F w z pair cost : Nat) :
    M.D (fun m => InnerCut M (m F) (m w) (m z) (m pair) (m cost)) := by
  unfold InnerCut
  repeat first | apply dIsRadius | apply dCompare | apply dCutTest | apply D.orderedEq |
    apply D.both | apply D.some | apply D.neg

theorem inner_cut_graph (U : GroupCode M) (F : M.obj) :
    ∃ K, ∀ x y, M.mem x U.carrier → M.mem y U.carrier → ∀ q : Radius M,
      q.small K x y ↔ ∃ u : Radius M, u.le q ∧ ¬ q.le u ∧ u.small F x y := by
  obtain ⟨X,A⟩ := M.cartesian U.carrier U.carrier
  obtain ⟨Q,H⟩ := M.cartesian M.omega M.omega
  obtain ⟨K,k⟩ := M.relate X Q (push F (push M.omega (M.env M.empty)))
    (fun s => InnerCut M (s 2) (s 3) (s 4) (s 0) (s 1)) (dInnerCut M 5 6 7 0 1)
  change M.Rel X Q K (InnerCut M F M.omega M.empty) at k
  refine ⟨K,?_⟩
  intro x y hx hy q
  unfold Radius.small
  rw [k.2 _ _ ((A _).mpr ⟨x,y,hx,hy,rfl⟩) ((H _).mpr ⟨_,_,q.numNat,q.denNat,rfl⟩)]
  constructor
  · rintro ⟨_,_,_,_,_,_,a,b,rad,le,no,c⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj a
    obtain ⟨rfl,rfl⟩ := ordered_inj b
    let u := actual_radius rad
    exact ⟨u,(compare_iff u q).mp le,fun h => no ((compare_iff q u).mpr h),
      (cut_test_iff u _ _ _).mp c⟩
  · rintro ⟨u,le,no,c⟩
    exact ⟨x,y,_,_,_,_,rfl,rfl,radius_valid u,(compare_iff u q).mpr le,
      fun h => no ((compare_iff q u).mp h),(cut_test_iff u _ _ _).mpr c⟩

theorem unmix_row (il : Embedding L U f) (ir : Embedding R U g) {q : Radius M}
    (row : PairedRow M M.omega M.empty L.carrier R.carrier f g d e M.empty x y
      (M.ordered q.num q.den)) :
    (∃ a b, M.mem a L.carrier ∧ M.mem b L.carrier ∧ M.app f a = x ∧ M.app f b = y ∧ q.small d a b) ∨
    (∃ a b, M.mem a R.carrier ∧ M.mem b R.carrier ∧ M.app g a = x ∧ M.app g b = y ∧ q.small e a b) := by
  obtain ⟨_,_,eq,_,k⟩ := row
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  rcases k with k|k|k|k
  · exact .inl (decode_embedded il.1.1 il.1.1 q k)
  · exact .inr (decode_embedded ir.1.1 ir.1.1 q k)
  · exact (no_empty_edge k).elim
  · exact (no_empty_edge k).elim

theorem PairGraph.rounded (P : PairGraph U Q L.carrier R.carrier f g d e M.empty F)
    (il : Embedding L U f) (ir : Embedding R U g)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    (q : Radius M) (hit : q.small F x y) :
    ∃ u : Radius M, u.le q ∧ ¬ q.le u ∧ u.small F x y := by
  obtain ⟨K,read⟩ := inner_cut_graph U F
  have first : ∀ a b, M.mem a U.carrier → M.mem b U.carrier → ∀ u : Radius M,
      PairedRow M M.omega M.empty L.carrier R.carrier f g d e M.empty a b
        (M.ordered u.num u.den) → u.small K a b := by
    intro a b ha hb u h
    apply (read a b ha hb u).mpr
    rcases unmix_row il ir h with ⟨i,j,hi,hj,rfl,rfl,c⟩|⟨i,j,hi,hj,rfl,rfl,c⟩
    · obtain ⟨v,le,no,t⟩ := DL.rounded i j hi hj u c
      exact ⟨v,le,no,P.left il hi hj t⟩
    · obtain ⟨v,le,no,t⟩ := DR.rounded i j hi hj u c
      exact ⟨v,le,no,P.right ir hi hj t⟩
  have result : (x = U.id ∧ y = U.id) ∨ ∃ r : Radius M, r.le q ∧ r.small K x y := by
    apply paired_induction U K first _ ((P.read _ _ hx hy q).mp hit)
    intro a b i j ha hb hi hj u v w sum h row
    obtain ⟨r,le,no,c⟩ := (read a b ha hb u).mp h
    obtain ⟨s,add⟩ := radius_sum_exists r v
    have z := price_strict_left le no add sum
    exact (read _ _ (product_mem U ha hi) (product_mem U hb hj) w).mpr
      ⟨s,z.1,z.2,P.append ha hb hi hj add c row⟩
  rcases result with ⟨rfl,rfl⟩|⟨r,le,k⟩
  · obtain ⟨v,hv,no,_⟩ := DL.rounded _ _ L.unit_mem L.unit_mem q (DL.diag _ L.unit_mem q)
    exact ⟨v,hv,no,P.identity v⟩
  obtain ⟨s,hs,no,t⟩ := (read x y hx hy r).mp k
  exact ⟨s,exact_radius_compare_trans hs le,fun b => no (exact_radius_compare_trans le b),t⟩

theorem PairGraph.symm (P : PairGraph U Q L.carrier R.carrier f g d e M.empty F)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    (q : Radius M) (hit : q.small F x y) : q.small F y x := by
  obtain ⟨v,n,l,r,c,t,m,nw,lm,rm,cm,lx,ry,rows,tape,last⟩ := (P.read _ _ hx hy q).mp hit
  refine (P.read _ _ hy hx q).mpr ⟨v,n,r,l,c,t,m,nw,rm,lm,cm,ry,lx,?_,tape,last⟩
  intro i b a j hi ib ia ij
  obtain ⟨s,u,eq,rad,h⟩ := rows i a b j hi ia ib ij
  refine ⟨s,u,eq,rad,?_⟩
  let w := actual_radius rad
  rcases h with ⟨x,y,xh,yh,fx,fy,e⟩|⟨x,y,xh,yh,gx,gy,e⟩|h|h
  · exact .inl ⟨y,x,yh,xh,fy,fx,(cut_test_iff w _ _ _).mpr
      (DL.symm _ _ xh yh w ((cut_test_iff w _ _ _).mp e))⟩
  · exact .inr (.inl ⟨y,x,yh,xh,gy,gx,(cut_test_iff w _ _ _).mpr
      (DR.symm _ _ xh yh w ((cut_test_iff w _ _ _).mp e))⟩)
  · exact (no_empty_edge h).elim
  · exact (no_empty_edge h).elim
end IU16410.DouchaMixed
