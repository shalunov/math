import TapeNormalize16410

/-! Collapse adjacent indices in actual graphs. Prefix scans use
the same deletion at the level of cuts, retaining the lower cut. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A m w i x u s : M.obj}

structure Joined (M : ZFCModel.{0}) (A m i w x u : M.obj) : Prop where
  graph : M.Map u m A
  before : ∀ j, M.mem j m → M.mem j i → M.app u j = M.app w j
  atIndex : M.app u i = x
  after : ∀ j, M.mem j m → M.mem i j → M.app u j = M.app w (M.succ j)

theorem join_rows (hm : M.mem m M.omega) (hi : M.mem i m)
    (W : M.Map w (M.succ m) A) (v : M.mem x A) :
    ∃ u, Joined M A m i w x u := by
  obtain ⟨R,r⟩ := M.relate m A (push i (push w (M.env x)))
    (fun t => (M.mem (t 0) (t 2) ∧ M.atPair (t 3) (t 0) (t 1)) ∨
      (t 0 = t 2 ∧ t 1 = t 4) ∨
      (M.mem (t 2) (t 0) ∧ ∃ a, a = M.succ (t 0) ∧ M.atPair (t 3) a (t 1))) (by sets16410)
  change M.Rel m A R (fun j b => (M.mem j i ∧ M.atPair w j b) ∨ (j = i ∧ b = x) ∨
    (M.mem i j ∧ ∃ a, a = M.succ j ∧ M.atPair w a b)) at r
  have cases (j) (hj : M.mem j m) := M.omega_ord.2.2 _ _ (budget_omega_down hm hj) (budget_omega_down hm hi)
  obtain ⟨u,U,read⟩ := select r (fun j hj => by
    rcases cases j hj with e|b|a
    · exact ⟨_,v,.inr (.inl ⟨e,rfl⟩)⟩
    · have z := W.2 _ ((M.mem_succ _ _).mpr (.inl hj))
      exact ⟨_,z.1,.inl ⟨b,z.2⟩⟩
    have z := W.2 _ (budget_succ_in_prefix hm hj)
    exact ⟨_,z.1,.inr (.inr ⟨a,_,rfl,z.2⟩)⟩)
  refine ⟨u,U,?_,?_,?_⟩
  · intro j hj b
    rcases read j hj with ⟨_,k⟩|⟨rfl,_⟩|⟨a,_⟩
    · exact (map_at W k).symm
    · exact (not_self M _ b).elim
    exact (not_self M _ (M.omega_ord.2.1 _ (budget_omega_down hm hi) _ b _ a)).elim
  · rcases read i hi with ⟨b,_⟩|⟨_,k⟩|⟨a,_⟩
    · exact (not_self M _ b).elim
    · exact k
    exact (not_self M _ a).elim
  intro j hj a
  rcases read j hj with ⟨b,_⟩|⟨rfl,_⟩|⟨_,_,rfl,k⟩
  · exact (not_self M _ (M.omega_ord.2.1 _ (budget_omega_down hm hi) _ b _ a)).elim
  · exact (not_self M _ a).elim
  exact (map_at W k).symm

theorem join_scan (G : GroupCode M) (hm : M.mem m M.omega) (hi : M.mem i m)
    (W : M.Map w (M.succ m) G.carrier) (S : WordScan G w (M.succ m) s)
    (J : Joined M G.carrier m i w (G.prod (M.app w i) (M.app w (M.succ i))) u) :
    ∃ p, WordScan G u m p ∧ M.app p m = M.app s (M.succ m) := by
  have k := (M.mem_succ _ _).mpr (.inl hi)
  have cur := (S.map.2 _ ((M.mem_succ _ _).mpr (.inl k))).1
  obtain ⟨p,P⟩ := join_rows (M.laws.infinity.1.2 _ hm) k S.map cur
  have early (j) (hj : M.mem j (M.succ m)) (b : M.mem j (M.succ i)) : M.app p j = M.app s j := by
    rcases (M.mem_succ _ _).mp b with lt|rfl
    · exact P.before j hj lt
    exact P.atIndex
  refine ⟨p,⟨P.graph,(early _ (budget_zero_in_prefix hm)
    (budget_zero_in_prefix (budget_omega_down hm hi))).trans S.start,?_⟩,
    P.after m ((M.mem_succ _ _).mpr (.inr rfl)) hi⟩
  intro j hj
  have top := (M.mem_succ _ _).mpr (.inl hj)
  have nxt := budget_succ_in_prefix hm hj
  rcases M.omega_ord.2.2 _ _ (budget_omega_down hm hj) (budget_omega_down hm hi) with rfl|b|a
  · rw [P.atIndex,J.atIndex,P.after _ nxt ((M.mem_succ _ _).mpr (.inr rfl)),S.step _ nxt,S.step _ top]
    exact G.assoc _ _ _ cur (W.2 _ top).1 (W.2 _ nxt).1
  · rw [P.before _ top b,J.before _ hj b,early _ nxt (budget_succ_in_prefix (budget_omega_down hm hi) b)]
    exact S.step _ top
  rw [P.after _ top a,P.after _ nxt ((M.mem_succ _ _).mpr (.inl a)),J.after _ hj a]
  exact S.step _ nxt

theorem join_product {G U : GroupCode M} {f d a b c x' y' z : M.obj}
    (I : LiteralInclusion G U f) (D : MetricCuts G d)
    (X : SameFactorCut M G d a b c) (Y : SameFactorCut M G d x' y' z) :
    ∃ r t s : Radius M, c = M.ordered r.num r.den ∧ z = M.ordered t.num t.den ∧ r.sum t s ∧
      SameFactorCut M G d (U.prod a x') (U.prod b y') (M.ordered s.num s.den) := by
  obtain ⟨r,u,ha,hb,hit⟩ := X
  obtain ⟨t,v,hx,hy,hit'⟩ := Y
  obtain ⟨s,add⟩ := radius_sum_exists r t
  refine ⟨r,t,s,u,v,add,s,rfl,I.mul_mem ha hx,I.mul_mem hb hy,?_⟩
  rw [← I.mul ha hx,← I.mul hb hy]
  exact D.triangle _ _ _ (product_mem G ha hx) (product_mem G hb hx) (product_mem G hb hy) r t s add
    ((D.right _ _ _ hx ha hb r).mp hit) ((D.left _ _ _ hb hx hy t).mp hit')
end IU16410.DouchaMixed
