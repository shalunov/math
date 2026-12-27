import JoinRows16410

/-! Reassociation may change unreduced rational representatives.
Compare the two internal scans by cross multiplication at every cut. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 39000000
set_option maxRecDepth 13000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {a b c d e f : M.obj}
def rc (u : Radius M) := M.ordered u.num u.den

theorem rc_inj {q r : Radius M} (eq : rc q = rc r) : q = r := by
  cases q
  cases r
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  rfl

theorem rc_pos (q : Radius M) : rc q ≠ M.ordered M.empty M.one :=
  fun eq => q.numPos (ordered_inj eq).1

def CodeLE (M : ZFCModel.{0}) (u v : M.obj) : Prop :=
  (u = M.ordered M.empty M.one ∧ v = M.ordered M.empty M.one) ∨
  ∃ q r : Radius M, u = rc q ∧ v = rc r ∧ q.le r

def RawCodeLE (M : ZFCModel.{0}) (o z one u v : M.obj) : Prop :=
  (u = M.ordered z one ∧ v = M.ordered z one) ∨
  ∃ a b c d, u = M.ordered a b ∧ v = M.ordered c d ∧
    IsRadius M o z a b ∧ IsRadius M o z c d ∧ Compare M a b c d

theorem dRawCodeLE (M : ZFCModel.{0}) (o z one u v : Nat) :
    M.D (fun s => RawCodeLE M (s o) (s z) (s one) (s u) (s v)) := by
  unfold RawCodeLE
  repeat first | apply dIsRadius | apply dCompare | apply D.orderedEq | apply D.either | apply D.both | apply D.some

theorem code_le_iff : RawCodeLE M M.omega M.empty M.one a b ↔ CodeLE M a b := by
  constructor
  · rintro (h|⟨_,_,_,_,u,v,x,y,z⟩)
    · exact .inl h
    exact .inr ⟨actual_radius x,actual_radius y,u,v,(compare_iff _ _).mp z⟩
  rintro (h|⟨q,r,u,v,z⟩)
  · exact .inl h
  exact .inr ⟨_,_,_,_,u,v,radius_valid q,radius_valid r,(compare_iff _ _).mpr z⟩

theorem step_charge {q : Radius M} (k : BudgetStep M M.omega M.empty M.one a (rc q) b) :
    (a = M.ordered M.empty M.one ∧ b = rc q) ∨
    ∃ p u : Radius M, a = rc p ∧ b = rc u ∧ p.sum q u := by
  obtain ⟨r,u,eq,eu,z|⟨p,h,s⟩⟩ := budget_step_pos k
  · exact .inl ⟨z.1,eu.trans ((congrArg rc z.2.symm).trans eq.symm)⟩
  have e := rc_inj eq
  subst r
  exact .inr ⟨_,_,h,eu,s⟩

theorem step_after {q p : Radius M} (k : BudgetStep M M.omega M.empty M.one (rc p) (rc q) b) :
    ∃ u : Radius M, b = rc u ∧ p.sum q u := by
  obtain ⟨p',u,eq,h,s⟩ := (step_charge k).resolve_left (fun z => rc_pos p z.1)
  exact ⟨u,h,rc_inj eq ▸ s⟩

theorem copy_charge {q : Radius M}
    (k : BudgetStep M M.omega M.empty M.one (M.ordered M.empty M.one) (rc q) b) : b = rc q :=
  ((step_charge k).resolve_right (fun ⟨p,_,eq,_⟩ => rc_pos p eq.symm)).2

theorem price_next (le : CodeLE M a b)
    (u : BudgetStep M M.omega M.empty M.one a c d)
    (v : BudgetStep M M.omega M.empty M.one b c e) : CodeLE M d e := by
  obtain ⟨q,rfl⟩ := positive_code_radius u.1
  rcases le with ⟨rfl,rfl⟩|⟨p,t,rfl,rfl,h⟩
  · exact .inr ⟨q,q,copy_charge (q := q) u,copy_charge (q := q) v,price_refl _⟩
  obtain ⟨r,x,s⟩ := step_after (q := q) u
  obtain ⟨w,y,t⟩ := step_after (q := q) v
  exact .inr ⟨r,w,x,y,price_mono_left h s t⟩

theorem price_double {r t s : Radius M} (le : CodeLE M a b) (sum : r.sum t s)
    (u : BudgetStep M M.omega M.empty M.one a (rc s) c)
    (v : BudgetStep M M.omega M.empty M.one b (rc r) d)
    (w : BudgetStep M M.omega M.empty M.one d (rc t) e) : CodeLE M c e := by
  rcases le with ⟨rfl,rfl⟩|⟨p,q,rfl,rfl,h⟩
  · rw [copy_charge v] at w
    obtain ⟨m,x,s'⟩ := step_after w
    exact .inr ⟨s,m,copy_charge u,x,price_mono_left (price_refl _) sum s'⟩
  obtain ⟨m,x,s'⟩ := step_after u
  obtain ⟨n,y,t'⟩ := step_after v
  subst d
  obtain ⟨k,z,r'⟩ := step_after w
  obtain ⟨l,l'⟩ := radius_sum_exists q s
  exact .inr ⟨m,k,x,z,exact_radius_compare_trans (price_mono_left h s' l') (price_assoc t' sum r' l').2⟩

theorem budget_compare {m u v Q : M.obj}
    (hm : M.mem m M.omega) (U : M.Map u (M.succ m) Q) (V : M.Map v (M.succ m) Q)
    (start : CodeLE M (M.app u M.empty) (M.app v M.empty))
    (step : ∀ j, M.mem j m → CodeLE M (M.app u j) (M.app v j) →
      CodeLE M (M.app u (M.succ j)) (M.app v (M.succ j))) :
    CodeLE M (M.app u m) (M.app v m) := by
  let P (j) := M.mem j (M.succ m) → ∀ a b, M.atPair u j a → M.atPair v j b →
    RawCodeLE M M.omega M.empty M.one a b
  have all : ∀ j, M.mem j M.omega → P j := by
    refine M.induct (push (M.succ m) (push u (push v (push M.omega (push M.empty (M.env M.one))))))
      (fun z => M.mem (z 0) (z 1) → ∀ a b, M.atPair (z 2) (z 0) a → M.atPair (z 3) (z 0) b →
        RawCodeLE M (z 4) (z 5) (z 6) a b)
      (by repeat first | apply dRawCodeLE | apply D.imp | apply D.every | apply D.atom | apply D.atPair) ?_ ?_
    · intro _ a b x y
      exact code_le_iff.mpr ((map_at U x) ▸ (map_at V y) ▸ start)
    intro j _ ih h a b x y
    have jn := insertion_predecessor_row hm h
    have k := (M.mem_succ _ _).mpr (.inl jn)
    have old := code_le_iff.mp (ih k _ _ (U.2 _ k).2 (V.2 _ k).2)
    exact code_le_iff.mpr ((map_at U x) ▸ (map_at V y) ▸ step _ jn old)
  have top := (M.mem_succ m m).mpr (.inr rfl)
  exact code_le_iff.mp (all m hm top _ _ (U.2 _ top).2 (V.2 _ top).2)

theorem join_budget {m i w u p q Q : M.obj} {r t s : Radius M}
    (hm : M.mem m M.omega) (hi : M.mem i m)
    (P : BudgetTape M w (M.succ m) Q p) (J : Joined M Q m i w (rc s) u)
    (H : BudgetTape M u m Q q)
    (a : M.app w i = rc r) (b : M.app w (M.succ i) = rc t) (sum : r.sum t s) :
    CodeLE M (M.app q m) (M.app p (M.succ m)) := by
  have k := (M.mem_succ _ _).mpr (.inl hi)
  have cur := (P.graph.2 _ ((M.mem_succ _ _).mpr (.inl k))).1
  obtain ⟨v,V⟩ := join_rows (M.laws.infinity.1.2 _ hm) k P.graph cur
  have early (j) (hj : M.mem j (M.succ m)) (b : M.mem j (M.succ i)) : M.app v j = M.app p j := by
    rcases (M.mem_succ _ _).mp b with lt|rfl
    · exact V.before j hj lt
    exact V.atIndex
  rw [← V.after m ((M.mem_succ _ _).mpr (.inr rfl)) hi]
  refine budget_compare hm H.graph V.graph (.inl ⟨H.initial,
    (early _ (budget_zero_in_prefix hm) (budget_zero_in_prefix (budget_omega_down hm hi))).trans P.initial⟩) ?_
  intro j hj le
  have top := (M.mem_succ _ _).mpr (.inl hj)
  have nxt := budget_succ_in_prefix hm hj
  have h := H.next _ hj
  rcases M.omega_ord.2.2 _ _ (budget_omega_down hm hj) (budget_omega_down hm hi) with eq|lt|gt
  · subst j
    rw [V.atIndex] at le
    rw [J.atIndex] at h
    rw [V.after _ nxt ((M.mem_succ _ _).mpr (.inr rfl))]
    exact price_double le sum h (a ▸ P.next _ top) (b ▸ P.next _ nxt)
  · rw [V.before _ top lt] at le
    rw [J.before _ hj lt] at h
    rw [early _ nxt (budget_succ_in_prefix (budget_omega_down hm hi) lt)]
    exact price_next le h (P.next _ top)
  rw [V.after _ top gt] at le
  rw [J.after _ hj gt] at h
  rw [V.after _ nxt ((M.mem_succ _ _).mpr (.inl gt))]
  exact price_next le h (P.next _ nxt)
end IU16410.DouchaMixed
