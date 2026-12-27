import JoinBudget16410

/-! Strictly shorten one complete charged tape in the original model.
Both products stay fixed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {L R U : GroupCode M}
variable {Q f g d e x y m l r c p q u : M.obj}

def Admits (L R U : GroupCode M) (Q d e x y n : M.obj) (bound : Radius M) : Prop :=
  ∃ l r c p q u, FactorTape L R U Q d e x y n l r c p q u ∧
    ∃ a : Radius M, M.app u n = rc a ∧ a.le bound ∧ ¬bound.le a

theorem positive_tape {i : M.obj} (H : MultipliableTape M L R d e m l r c) (hi : M.mem i m) :
    PositiveCode M M.omega M.empty (M.app c i) := by
  rcases H i hi with ⟨a,h,_⟩|⟨a,h,_⟩ <;> exact h.symm ▸ positive_code a

theorem shorten_neighbors (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (DL : MetricCuts L d) (DR : MetricCuts R e)
    (Qprod : M.Product M.omega M.omega Q) (hm : M.mem m M.omega)
    (H : FactorTape L R U Q d e x y (M.succ m) l r c p q u)
    (near : Neighbors L R d e (M.succ m) l r c)
    {b bound : Radius M} (tm : Terminal M M.omega M.empty M.one (M.succ m) u b.num b.den)
    (le : b.le bound) (lt : ¬bound.le b) :
    Admits L R U Q d e x y m bound := by
  have hn := M.laws.infinity.1.2 _ hm
  obtain ⟨i,k,t,arm⟩ := near
  have hi := insertion_predecessor_row hm t
  let a := U.prod (M.app l i) (M.app l (M.succ i))
  let z := U.prod (M.app r i) (M.app r (M.succ i))
  obtain ⟨l',J⟩ := join_rows hm hi H.left (product_mem U (H.left.2 _ k).1 (H.left.2 _ t).1)
  obtain ⟨r',K⟩ := join_rows hm hi H.right (product_mem U (H.right.2 _ k).1 (H.right.2 _ t).1)
  obtain ⟨p',P,px⟩ := join_scan U hm hi H.left H.scanL J
  obtain ⟨q',V,qy⟩ := join_scan U hm hi H.right H.scanR K
  obtain ⟨v,w,s,iv,iw,sum,row⟩ : ∃ v w s : Radius M, M.app c i = rc v ∧
      M.app c (M.succ i) = rc w ∧ v.sum w s ∧
      (SameFactorCut M L d a z (rc s) ∨ SameFactorCut M R e a z (rc s)) := by
    rcases arm with ⟨j,h⟩|⟨j,h⟩
    · obtain ⟨_,_,_,i1,i2,b,both⟩ := join_product IL DL j h
      exact ⟨_,_,_,i1,i2,b,.inl both⟩
    obtain ⟨_,_,_,i1,i2,b,both⟩ := join_product IR DR j h
    exact ⟨_,_,_,i1,i2,b,.inr both⟩
  have sm : M.mem (rc s) Q := (Qprod _).mpr ⟨_,_,s.numNat,s.denNat,rfl⟩
  obtain ⟨c',C⟩ := join_rows hm hi H.cost sm
  have pair : MultipliableTape M L R d e m l' r' c' := by
    intro j hj
    rcases M.omega_ord.2.2 _ _ (budget_omega_down hm hj) (budget_omega_down hm hi) with eq|b|b
    · subst j
      rw [J.atIndex,K.atIndex,C.atIndex]
      exact row
    · rw [J.before _ hj b,K.before _ hj b,C.before _ hj b]
      exact H.paired j ((M.mem_succ _ _).mpr (.inl hj))
    rw [J.after _ hj b,K.after _ hj b,C.after _ hj b]
    exact H.paired _ (budget_succ_in_prefix hm hj)
  obtain ⟨u',T⟩ := budget_tape_exists hm Qprod C.graph (fun _ hj => positive_tape pair hj)
  have cmp := join_budget hm hi H.tape C T iv iw sum
  obtain ⟨o,oe,ol⟩ := positive_terminal_radius (bound := b) (nonempty_set k) H.tape tm
  obtain ⟨r1,r2,eq1,eq2,h⟩ := cmp.resolve_left (fun z => rc_pos o (oe.symm.trans z.2))
  have same : o = r2 := rc_inj (oe.symm.trans eq2)
  subst r2
  have price := exact_radius_compare_trans h ol
  exact ⟨l',r',c',p',q',u',⟨J.graph,K.graph,C.graph,pair,P,V,px.trans H.totalL,qy.trans H.totalR,T⟩,
    r1,eq1,exact_radius_compare_trans price le,fun bad => lt (exact_radius_compare_trans bad price)⟩

theorem middle_price (D : MetricCuts L d) {a b : Radius M} (le : a.le b) (lt : ¬b.le a) :
    ∃ t : Radius M, a.le t ∧ ¬t.le a ∧ t.le b ∧ ¬b.le t := by
  obtain ⟨v,w,s,h⟩ := radius_positive_slack b a le lt
  obtain ⟨r,j,k,_⟩ := D.rounded _ _ L.unit_mem L.unit_mem v (D.diag _ L.unit_mem _)
  obtain ⟨t,u⟩ := radius_sum_exists a r
  obtain ⟨m,o⟩ := radius_sum_exists r a
  obtain ⟨n,p⟩ := radius_sum_exists v a
  have less := price_strict_left j k o p
  have small := radius_sum_strict_left u
  refine ⟨t,small.1,small.2,exact_radius_compare_trans (price_mono_right j u s) h,?_⟩
  intro bad
  exact less.2 (exact_radius_compare_trans (price_swap p s)
    (exact_radius_compare_trans h (exact_radius_compare_trans bad (price_swap u o))))
end IU16410.DouchaMixed
